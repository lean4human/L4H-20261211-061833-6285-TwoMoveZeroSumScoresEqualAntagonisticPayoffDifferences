import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (smaller larger : Nat), 0 < smaller → smaller < larger → ∀ heap : Nat,
    -- Previous values are stored from the most recent heap down to zero.
    -- At a new heap, a legal move of size s uses index s minus one.
    let zeroSumValues :=
      Nat.rec (motive := fun _ => List Int) [0] (fun previousHeap values =>
        let currentHeap := previousHeap + 1
        let scoreWithMove := fun (move : Nat) =>
          (move : Int) - (values[move - 1]?).getD 0
        let score :=
          if currentHeap < smaller then 0
          else if currentHeap < larger then scoreWithMove smaller
          else max (scoreWithMove smaller) (scoreWithMove larger)
        score :: values) heap
    let antagonisticValues :=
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
    let zeroSum := (zeroSumValues[0]?).getD 0
    let antagonistic : Nat × Nat := (antagonisticValues[0]?).getD (0, 0)
    zeroSum = (antagonistic.1 : Int) - (antagonistic.2 : Int)
