import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat

def tongjunBinom (n i : Nat) : ℚ := (Nat.choose (n - 1) i : ℚ)

def tongjunDouble (n r : Nat) : ℚ :=
  ∑ j ∈ Finset.range (n - r), ∑ l ∈ Finset.range (n - r - 1 - j),
    tongjunBinom n j * tongjunBinom n l

def tongjunFirst (n : Nat) : ℚ :=
  ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range l, ∑ j ∈ Finset.range k,
    (((l - k) * (l - j) : Nat) : ℚ) /
      (((k + 1) * (l + 1) * (n - j) * (n - l) : Nat) : ℚ) *
      tongjunBinom n l ^ 2 * tongjunBinom n k * tongjunBinom n j

def tongjunSecond (n : Nat) : ℚ :=
  ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range l, ∑ j ∈ Finset.range k,
    (((k - j) * (l - k) : Nat) : ℚ) /
      (((k + 1) * (l + 1) * (n - k) * (n - j) : Nat) : ℚ) *
      tongjunBinom n l * tongjunBinom n k ^ 2 * tongjunBinom n j

def tongjunThird (n : Nat) : ℚ :=
  ∑ m ∈ Finset.range n, ∑ l ∈ Finset.range m, ∑ k ∈ Finset.range l, ∑ j ∈ Finset.range k,
    (((l - j) * (m - k) : Nat) : ℚ) /
      (((k + 1) * (m + 1) * (n - l) * (n - j) : Nat) : ℚ) *
      tongjunBinom n m * tongjunBinom n l * tongjunBinom n k * tongjunBinom n j

def wishpool_target_prop : Prop :=
  ∀ n : Nat, 4 ≤ n →
    (Nat.choose (2 * n - 2) (n - 3) : ℚ) * tongjunDouble n 0 -
      (Nat.choose (2 * n - 2) (n - 1) : ℚ) * tongjunDouble n 2 =
    2 * (n : ℚ) ^ 2 * tongjunFirst n +
      (n : ℚ) ^ 2 * tongjunSecond n +
      2 * (n : ℚ) ^ 2 * tongjunThird n
