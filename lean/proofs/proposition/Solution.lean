import Target

def smZ (smaller larger heap : ℕ) : List ℤ :=
      Nat.rec (motive := fun _ => List Int) [0] (fun previousHeap values =>
        let currentHeap := previousHeap + 1
        let scoreWithMove := fun (move : Nat) =>
          (move : Int) - (values[move - 1]?).getD 0
        let score :=
          if currentHeap < smaller then 0
          else if currentHeap < larger then scoreWithMove smaller
          else max (scoreWithMove smaller) (scoreWithMove larger)
        score :: values) heap

def smP (smaller larger heap : ℕ) : List (ℕ × ℕ) :=
      Nat.rec (motive := fun _ => List (Nat × Nat)) [(0, 0)] (fun previousHeap values =>
        let currentHeap := previousHeap + 1
        let payoffWithMove := fun (move : Nat) =>
          let continuation := (values[move - 1]?).getD (0, 0)
          (move + continuation.2, continuation.1)
        let payoff :=
          if currentHeap < smaller then (0, 0)
          else if currentHeap < larger then payoffWithMove smaller
          else
            let smallMove := payoffWithMove smaller
            let largeMove := payoffWithMove larger
            if smallMove.1 > largeMove.1 ∨
                (smallMove.1 = largeMove.1 ∧ smallMove.2 ≤ largeMove.2) then smallMove
            else largeMove
        payoff :: values) heap


def smV (a b n : ℕ) := ((smP a b n)[0]?).getD (0,0)
def smScore (a b n : ℕ) := ((smZ a b n)[0]?).getD 0

lemma smLookup {α : Type} (f : ℕ → List α) (h : ∀ n, ∃ u, f (n+1) = u :: f n)
    (n i : ℕ) (hi : i ≤ n) : (f n)[i]? = (f (n-i))[0]? := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨u,hu⟩ := h n
      rw [hu,List.getElem?_cons_succ,Nat.succ_sub_succ]
      exact ih n (by omega)

def smMove (d : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (d+p.2,p.1)
def smPick (p q : ℕ × ℕ) := if p.1 > q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) then p else q

lemma smRec (a b : ℕ) (ha : 0 < a) (hab : a < b) (n : ℕ) :
    smV a b n = if n < a then (0,0) else
    if n < b then smMove a (smV a b (n-a)) else
    smPick (smMove a (smV a b (n-a))) (smMove b (smV a b (n-b))) := by
  cases n with
  | zero => rw [ite_eq_left ha]; rfl
  | succ n =>
    have hh (i : ℕ) (hi : 0 < i) (h : i ≤ n+1) :
        ((smP a b n)[i-1]?).getD (0,0) = smV a b (n+1-i) := by
      rw [smLookup (smP a b) (fun _ => ⟨_,rfl⟩) n (i-1) (by omega),
        show n-(i-1) = n+1-i by omega]
      rfl
    conv_lhs => change (if n+1 < a then (0,0) else if n+1 < b then
      smMove a (((smP a b n)[a-1]?).getD (0,0)) else
      smPick (smMove a (((smP a b n)[a-1]?).getD (0,0)))
        (smMove b (((smP a b n)[b-1]?).getD (0,0))))
    split_ifs
    · rfl
    · rw [hh a ha (by omega)]
    · rw [hh a ha (by omega),hh b (by omega) (by omega)]

def smMinus (a : ℕ) (z : ℤ) := (a:ℤ) - z

lemma smZR (a b : ℕ) (ha : 0 < a) (hab : a < b) (n : ℕ) :
    smScore a b n = if n < a then 0 else
    if n < b then smMinus a (smScore a b (n-a)) else
    max (smMinus a (smScore a b (n-a))) (smMinus b (smScore a b (n-b))) := by
  cases n with
  | zero => rw [ite_eq_left ha]; rfl
  | succ n =>
    have hh (i : ℕ) (hi : 0 < i) (h : i ≤ n+1) :
        ((smZ a b n)[i-1]?).getD 0 = smScore a b (n+1-i) := by
      rw [smLookup (smZ a b) (fun _ => ⟨_,rfl⟩) n (i-1) (by omega),
        show n-(i-1) = n+1-i by omega]
      rfl
    conv_lhs => change (if n+1 < a then 0 else if n+1 < b then
      smMinus a (((smZ a b n)[a-1]?).getD 0) else
      max (smMinus a (((smZ a b n)[a-1]?).getD 0))
        (smMinus b (((smZ a b n)[b-1]?).getD 0)))
    split_ifs
    · rfl
    · rw [hh a ha (by omega)]
    · rw [hh a ha (by omega),hh b (by omega) (by omega)]

def smGood (a b : ℕ) (p q : ℕ × ℕ) : Prop :=
  p.1 ≤ q.1 ∧ (b+p.2 < a+q.2 → p.1 = q.1)

lemma smBig (a b : ℕ) (ha : 0 < a) (hab : a < b) (n : ℕ)
    (h : smGood a b (smV a b n) (smV a b (n+(b-a)))) :
    smV a b (n+b) =
    (max (a+(smV a b (n+(b-a))).2) (b+(smV a b n).2), (smV a b n).1) := by
  rw [smRec a b ha hab (n+b),ite_eq_right (by omega),ite_eq_right (by omega),
    Nat.add_sub_cancel,show n+b-a = n+(b-a) by omega]
  unfold smGood at h
  unfold smPick smMove
  dsimp only
  rcases h with ⟨hm,ht⟩
  split
  next hx =>
    rcases hx with hx | ⟨hx,hx'⟩
    · rw [max_eq_left (le_of_lt hx),ht hx]
    · rw [max_eq_left (le_of_eq hx.symm),le_antisymm hx' hm]
  next hx =>
    rw [max_eq_right (le_of_not_gt (fun h => hx (Or.inl h)))]

lemma smEqual (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (h : ∀ n, smGood a b (smV a b n) (smV a b (n+(b-a)))) (n : ℕ) :
    smScore a b n = ((smV a b n).1:ℤ) - (smV a b n).2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [smZR a b ha hab n]
    by_cases hn : n < a
    · rw [ite_eq_left hn,smRec a b ha hab n,ite_eq_left hn]
      simp
    rw [ite_eq_right hn,ih (n-a) (by omega)]
    by_cases hb : n < b
    · rw [ite_eq_left hb,smRec a b ha hab n,ite_eq_right hn,ite_eq_left hb]
      simp only [smMove,smMinus]
      omega
    rw [ite_eq_right hb,ih (n-b) (by omega)]
    have he := smBig a b ha hab (n-b) (h _)
    have hg := h (n-b)
    unfold smGood at hg
    rw [Nat.sub_add_cancel (by omega),show n-b+(b-a) = n-a by omega] at he
    rw [show n-b+(b-a) = n-a by omega] at hg
    rw [he]
    simp only [smMinus]
    omega

variable {a b : ℕ}

lemma smLow (ha : 0 < a) (hab : a < b) {n : ℕ} (hn : n < b) :
    (smV a b n).2 ≤ (smV a b n).1 ∧ (smV a b n).1 ≤ (smV a b n).2+a ∧
    (smV a b n).1 + (smV a b n).2 ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [smRec a b ha hab n,ite_eq_left hn]
    split
    · simp
    · have h := ih (n-a) (by omega) (by omega)
      simp only [smMove]
      omega

def smFar (a b : ℕ) (p q : ℕ × ℕ) :=
  p.1 ≤ q.1 ∧ q.1 ≤ p.1+(b-a) ∧ p.2 ≤ q.2 ∧ q.2 ≤ p.2+(b-a)

lemma smFarBig (ha : 0 < a) (hab : a < b) (n : ℕ)
    (h : smFar a b (smV a b n) (smV a b (n+(b-a)))) :
    smV a b (n+b) = (b+(smV a b n).2,(smV a b n).1) := by
  unfold smFar at h
  have e : smGood a b (smV a b n) (smV a b (n+(b-a))) := by unfold smGood; omega
  rw [smBig a b ha hab n e,max_eq_right (by omega)]

lemma smFarBound (ha : 0 < a) (hab : a < b) (hd : 2*a ≤ b) (n : ℕ) :
    smFar a b (smV a b n) (smV a b (n+(b-a))) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < a
    · have hh := smLow ha hab (n := n+(b-a)) (by omega)
      have hl := smLow ha hab (n := n+(b-a)-a) (by omega)
      have hu : (smV a b (n+(b-a)-a)).2 ≤ b-a-a := by
        rw [smRec a b ha hab (n+(b-a)-a),ite_eq_left (by omega : n+(b-a)-a < b)]
        split
        · simp
        · have hh' := smLow ha hab (n := n+(b-a)-a-a) (by omega)
          simp only [smMove]
          omega
      have he := smRec a b ha hab (n+(b-a))
      rw [ite_eq_right (by omega : ¬ n+(b-a) < a),ite_eq_left (by omega)] at he
      rw [he] at hh
      simp only [smMove] at hh
      rw [smRec a b ha hab n,ite_eq_left h,he]
      unfold smFar smMove
      dsimp
      omega
    have hi := ih (n-a) (by omega)
    rw [show n+(b-a) = n-a+b by omega,smFarBig ha hab _ hi]
    by_cases hn : n < b
    · rw [smRec a b ha hab n,ite_eq_right h,ite_eq_left hn]
      unfold smFar smMove
      dsimp
      omega
    have hj := ih (n-b) (by omega)
    have e := smFarBig ha hab _ hj
    rw [Nat.sub_add_cancel (by omega)] at e
    rw [e]
    unfold smFar at hj ⊢
    rw [show n-b+(b-a) = n-a by omega] at hj
    dsimp
    omega

def smBand (a b n c : ℕ) (p : ℕ × ℕ) : Prop :=
  (n < 2*c+b → p.2 = c ∧ c ≤ p.1 ∧ p.1+c ≤ n ∧ (2*c+a ≤ n → c+a ≤ p.1)) ∧
  (2*c+b ≤ n → p.1 = c+b ∧ c ≤ p.2 ∧ p.2+c+b ≤ n ∧ (2*c+b+a ≤ n → c+a ≤ p.2))

def smBands (a b n : ℕ) :=
  ∀ c, b ∣ c → 2*c ≤ n → n < 2*c+2*b → smBand a b n c (smV a b n)

lemma smBandStep (ha : 0 < a) (hab : a < b) (hd : b < 2*a) (n : ℕ)
    (ih : ∀ t, t < n → smBands a b t)
    (rec : b ≤ n → smV a b n =
      (max (a+(smV a b (n-a)).2) (b+(smV a b (n-b)).2), (smV a b (n-b)).1)) :
    smBands a b n := by
  intro c hc hl hu
  by_cases hb : n < b
  · have he : c = 0 := by
      by_contra h
      have := Nat.le_of_dvd (by omega : 0 < c) hc
      omega
    rw [smRec a b ha hab n,ite_eq_left hb]
    by_cases h : n < a
    · rw [ite_eq_left h]
      unfold smBand
      dsimp
      omega
    rw [ite_eq_right h,smRec a b ha hab (n-a),ite_eq_left (by omega)]
    unfold smBand smMove
    dsimp
    omega
  rw [rec (by omega)]
  unfold smBand
  dsimp only
  by_cases h : n < 2*c+b
  · have hcb := Nat.le_of_dvd (by omega : 0 < c) hc
    have hc' := Nat.dvd_sub hc (dvd_refl b)
    have hp := (ih (n-b) (by omega) (c-b) hc' (by omega) (by omega)).2 (by omega)
    by_cases hx : n < 2*c+a
    · have hq := (ih (n-a) (by omega) (c-b) hc' (by omega) (by omega)).2 (by omega)
      omega
    · have hq := (ih (n-a) (by omega) c hc (by omega) (by omega)).1 (by omega)
      omega
  · have hp := (ih (n-b) (by omega) c hc (by omega) (by omega)).1 (by omega)
    have hq := ih (n-a) (by omega) c hc (by omega) (by omega)
    unfold smBand at hq
    omega

def smPair (a b t : ℕ) :=
  smGood a b (smV a b t) (smV a b (t+(b-a))) ∧
  (smV a b t).2 ≤ (smV a b (t+(b-a))).2

lemma smNear (ha : 0 < a) (hab : a < b) (hd : b < 2*a) (n : ℕ) :
    smBands a b n ∧ ∀ t, t+(b-a) = n → smPair a b t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have stepEq (u : ℕ) (hu : u ≤ n) (hb : b ≤ u) :
        smV a b u = (max (a+(smV a b (u-a)).2) (b+(smV a b (u-b)).2),
          (smV a b (u-b)).1) := by
      have h := (ih (u-b+(b-a)) (by omega)).2 (u-b) rfl
      have e := smBig a b ha hab (u-b) h.1
      rw [Nat.sub_add_cancel hb,show u-b+(b-a) = u-a by omega] at e
      exact e
    have bn := smBandStep ha hab hd n (fun t ht => (ih t ht).1) (stepEq n le_rfl)
    refine ⟨bn, ?_⟩
    intro t ht
    unfold smPair smGood
    rw [ht]
    have mono : (smV a b t).1 ≤ (smV a b n).1 ∧ (smV a b t).2 ≤ (smV a b n).2 := by
      by_cases ht0 : t < a
      · rw [smRec a b ha hab t,ite_eq_left ht0]
        simp
      have hb : b ≤ n := by omega
      rw [stepEq n le_rfl hb]
      by_cases ht1 : t < b
      · rw [smRec a b ha hab t,ite_eq_right ht0,ite_eq_left ht1,
          show n-b = t-a by omega]
        simp only [smMove]
        omega
      have h1 := (ih (n-a) (by omega)).2 (t-a) (by omega)
      have h2 := (ih (n-b) (by omega)).2 (t-b) (by omega)
      unfold smPair smGood at h1 h2
      rw [show t-a+(b-a) = n-a by omega] at h1
      rw [show t-b+(b-a) = n-b by omega] at h2
      rw [stepEq t (by omega) (by omega)]
      dsimp
      omega
    refine ⟨⟨mono.1, ?_⟩,mono.2⟩
    intro hgr
    let c := b*(t/(2*b))
    have hc : b ∣ c := dvd_mul_right _ _
    have hmod := Nat.mod_add_div t (2*b)
    rw [mul_assoc] at hmod
    have hm := Nat.mod_lt t (by omega : 0 < 2*b)
    have hl : 2*c ≤ t := by unfold c; omega
    have hu : t < 2*c+2*b := by unfold c; omega
    have bt := (ih t (by omega)).1 c hc hl hu
    unfold smBand at bt
    by_cases he : n < 2*c+2*b
    · have hh := bn c hc (by omega) he
      unfold smBand at hh
      omega
    · have hh := (bn (c+b) (dvd_add hc (dvd_refl b)) (by omega) (by omega)).1 (by omega)
      omega


theorem wishpool_solution : wishpool_target_prop := by
  intro a b ha hab n
  apply smEqual a b ha hab _ n
  intro t
  by_cases hd : 2*a ≤ b
  · have h := smFarBound ha hab hd t
    unfold smFar at h
    unfold smGood
    omega
  · exact ((smNear ha hab (by omega) (t+(b-a))).2 t rfl).1
