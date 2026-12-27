import Target
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- The two binomial minors in tongjun's MathOverflow question 482544
are w B A and w C B below. For the expanded question 483192, form
three determinants using strict prefixes, inclusive prefixes and
individual entries. Cauchy–Binet gives two copies of the four-index
sum. Subtracting the pointwise determinant removes the terms with
both endpoints equal. Reflection pairs the remaining outer boundaries. -/

namespace Tongjun
open Finset

abbrev Row := ℕ → ℚ

def pre (a : Row) (k : ℕ) := ∑ j ∈ range k, a j
def inc (a : Row) (k : ℕ) := pre a (k+1)
def dot (n : ℕ) (a b : Row) := ∑ k ∈ range n, a k * b k
def w (a b : Row) (j k : ℕ) := a j * b k - b j * a k
def det (n : ℕ) (a b c d : Row) :=
  dot n a c * dot n b d - dot n a d * dot n b c

lemma pre_succ (a : Row) (k : ℕ) : pre a (k+1) = pre a k + a k :=
  sum_range_succ _ _

lemma inc_eq (a : Row) (k : ℕ) : inc a k = pre a k + a k := pre_succ _ _

lemma dot_succ (n : ℕ) (a b : Row) :
    dot (n+1) a b = dot n a b + a n * b n := sum_range_succ _ _

/-- Two-column Cauchy–Binet, with the terms ordered by their larger index. -/
lemma cb (n : ℕ) (a b c d : Row) :
    det n a b c d =
    ∑ m ∈ range n, ∑ k ∈ range m, w a b k m * w c d k m := by
  induction n with
  | zero => simp [det, dot]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    simp only [det, dot_succ]
    have he : (∑ k ∈ range n, w a b k n * w c d k n) =
        dot n a c * (b n*d n) - dot n a d * (b n*c n) -
        dot n b c * (a n*d n) + dot n b d * (a n*c n) := by
      simp only [dot, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      unfold w
      ring
    rw [he]
    ring

lemma wedge_pre (a b : Row) {k m : ℕ} (h : k ≤ m) :
    w (pre a) (pre b) k m =
    ∑ l ∈ Ico k m, ∑ j ∈ range k, w a b j l := by
  have H (p q : Row) : (∑ l ∈ Ico k m, ∑ j ∈ range k, p j * q l) =
      pre p k * (pre q m - pre q k) := by
    simp only [← sum_mul, ← mul_sum, sum_Ico_eq_sub _ h, pre, mul_sub]
  simp only [w, sum_sub_distrib, H]
  ring

def slice (a b c d : Row) (m k l : ℕ) :=
  ∑ j ∈ range k, w a b j l * w c d k m

/-- For fixed k < m, strict prefixes sum over j < k ≤ l < m.
Inclusive prefixes give j ≤ k < l ≤ m. Remove the common endpoint
case j = k, l = m from the latter and separate the three boundaries. -/
lemma boundaries (a b c d : Row) {k m : ℕ} (h : k < m) :
    w (pre a) (pre b) k m * w c d k m +
    w (inc a) (inc b) k m * w c d k m - w a b k m * w c d k m =
    slice a b c d m k k + slice a b c d m k m +
    2 * (∑ l ∈ Ico (k+1) m, slice a b c d m k l) +
    ∑ l ∈ Ico (k+1) m, w a b k l * w c d k m := by
  have hw : w (inc a) (inc b) k m = w (pre a) (pre b) (k+1) (m+1) := rfl
  rw [hw, wedge_pre a b h.le, wedge_pre a b (Nat.succ_le_succ h.le),
    sum_eq_sum_Ico_succ_bot h, sum_Ico_succ_top h]
  simp only [sum_range_succ _ k, sum_add_distrib, slice, ← sum_mul]
  ring

lemma triangle (m : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ k ∈ range m, ∑ l ∈ Ico (k+1) m, f k l) =
    ∑ l ∈ range m, ∑ k ∈ range l, f k l := by
  simpa only [Nat.Ico_zero_eq_range] using sum_Ico_Ico_comm' 0 m f

def tri (n : ℕ) (f : ℕ → ℕ → ℕ → ℚ) :=
  ∑ m ∈ range n, ∑ k ∈ range m, ∑ j ∈ range k, f j k m

def quad (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℚ) :=
  ∑ m ∈ range n, ∑ l ∈ range m, ∑ k ∈ range l, ∑ j ∈ range k, f j k l m

lemma expand (n : ℕ) (a b c d : Row) :
    det n (pre a) (pre b) c d + det n (inc a) (inc b) c d - det n a b c d =
    tri n (fun j k m => w a b j k * w c d k m) +
    tri n (fun j k m => w a b j m * w c d k m) +
    2 * quad n (fun j k l m => w a b j l * w c d k m) +
    tri n (fun j k m => w a b j k * w c d j m) := by
  simp only [cb, tri, quad, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  rw [sum_congr (s₁ := range m) rfl (fun k hk => boundaries a b c d (mem_range.mp hk))]
  simp only [sum_add_distrib, mul_sum, triangle, slice]

lemma reflect_tri (n : ℕ) (f g : ℕ → ℕ → ℕ → ℚ)
    (h : ∀ j k m, j < k → k < m → m < n → f j k m = g (n-1-m) (n-1-k) (n-1-j)) :
    tri n f = tri n g := by
  unfold tri
  simp only [sum_sigma']
  refine sum_nbij' (fun x => ⟨n-1-x.2.2, n-1-x.2.1, n-1-x.1⟩)
    (fun x => ⟨n-1-x.2.2, n-1-x.2.1, n-1-x.1⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mem_sigma, mem_range, Sigma.forall, Sigma.mk.injEq, heq_eq_eq]
  all_goals intros; first | apply h <;> omega | omega

abbrev B := tongjunBinom
def A (n : ℕ) : Row
  | 0 => 0
  | i+1 => B n i
def C (n i : ℕ) := B n (i+1)

lemma inc_A (n : ℕ) : inc (A n) = pre (B n) := by
  funext i
  unfold inc pre
  rw [sum_range_succ']
  simp [A]

lemma pre_A (n i : ℕ) : pre (A n) i = pre (B n) (i-1) := by
  cases i with
  | zero => simp [pre]
  | succ i => exact congrFun (inc_A n) i

lemma reflect_B (n i : ℕ) (h : i < n) : B n (n-1-i) = B n i := by
  unfold B tongjunBinom
  rw [Nat.choose_symm (by omega : i ≤ n-1)]

lemma reflect_A (n i : ℕ) (h : i < n) : A n (n-1-i) = C n i := by
  by_cases hi : i+1 < n
  · rw [show n-1-i = n-1-(i+1)+1 by omega, A, reflect_B n (i+1) hi]
    rfl
  · rw [show n-1-i = 0 by omega, A]
    simp [C, B, tongjunBinom, Nat.choose_eq_zero_of_lt (show n-1 < i+1 by omega)]

lemma reflect_C (n i : ℕ) (h : i < n) : C n (n-1-i) = A n i := by
  rw [← reflect_A n (n-1-i) (by omega), show n-1-(n-1-i) = i by omega]

lemma mirror (n : ℕ) :
    tri n (fun j k m => w (B n) (A n) j k * w (C n) (B n) j m) =
    tri n (fun j k m => w (B n) (A n) j m * w (C n) (B n) k m) := by
  apply reflect_tri
  intro j k m hj hk hm
  simp only [w, reflect_A n j (by omega), reflect_B n j (by omega),
    reflect_B n m hm, reflect_A n m hm, reflect_C n k (by omega), reflect_B n k (by omega),
    reflect_C n j (by omega)]
  ring

lemma shift (n : ℕ) (hn : 4 ≤ n) (f : Row) (hf : f 0 = 0) :
    dot n f (C n) = dot n (fun i => f (i-1)) (B n) := by
  have hz : B n n = 0 := by
    simp [B, tongjunBinom, Nat.choose_eq_zero_of_lt (show n-1 < n by omega)]
  unfold dot C
  have hh := sum_range_succ' (fun i => f (i-1) * B n i) n
  rw [sum_range_succ] at hh
  simpa only [Nat.add_sub_cancel, Nat.zero_sub, hf, hz, zero_mul, mul_zero, add_zero] using hh.symm

lemma shift_pre (n : ℕ) (hn : 4 ≤ n) :
    dot n (pre (B n)) (C n) = dot n (pre (A n)) (B n) := by
  rw [shift n hn _ (by simp [pre])]
  simp only [dot, pre_A]

lemma shift_inc (n : ℕ) (hn : 4 ≤ n) :
    dot n (inc (B n)) (C n) = dot n (pre (B n)) (B n) := by
  have hz : B n n = 0 := by
    simp [B, tongjunBinom, Nat.choose_eq_zero_of_lt (show n-1 < n by omega)]
  have he := sum_range_succ' (fun i => pre (B n) i * B n i) n
  rw [sum_range_succ] at he
  simpa [dot, inc, C, hz, show pre (B n) 0 = 0 by simp [pre]] using he.symm

lemma double_eq (n r : ℕ) (hr : r < n) :
    tongjunDouble n r = dot n (fun i => pre (B n) (i-r)) (B n) := by
  let f := fun i => pre (B n) (i-r) * B n i
  change _ = ∑ i ∈ range n, f i
  rw [← sum_range_reflect f n]
  unfold tongjunDouble
  rw [← sum_range_add_sum_Ico (fun j => f (n-1-j)) (show n-r ≤ n by omega)]
  have hz : (∑ j ∈ Ico (n-r) n, f (n-1-j)) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp only [mem_Ico] at hj
    simp [f, show n-1-j-r = 0 by omega, pre]
  rw [hz, add_zero]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hj
  simp only [f, reflect_B n j (by omega), show n-1-j-r = n-r-1-j by omega, pre, ← mul_sum]
  exact mul_comm _ _

lemma dot_inc (n : ℕ) (a b : Row) :
    dot n (inc a) b = dot n (pre a) b + dot n a b := by
  simp only [dot, inc_eq, add_mul, sum_add_distrib]

lemma diag (n : ℕ) (hn : 4 ≤ n) :
    dot n (A n) (C n) = (Nat.choose (2*n-2) (n-3) : ℚ) := by
  rw [shift n hn _ (by rfl)]
  let f := fun i => A n (i-1) * B n i
  change (∑ i ∈ range n, f i) = _
  rw [← sum_range_reflect f n, ← sum_range_add_sum_Ico (fun i => f (n-1-i))
    (show (n-3)+1 ≤ n by omega)]
  have hz : (∑ j ∈ Ico (n-3+1) n, f (n-1-j)) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp only [mem_Ico] at hj
    simp [f, show n-1-j-1 = 0 by omega, A]
  rw [hz, add_zero, show 2*n-2 = (n-1)+(n-1) by omega, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hj
  dsimp only [f]
  rw [reflect_B n j (by omega), show n-1-j-1 = n-3-j+1 by omega, A,
    Nat.cast_mul, mul_comm]
  rfl

lemma center (n : ℕ) (hn : 4 ≤ n) :
    dot n (B n) (B n) = (Nat.choose (2*n-2) (n-1) : ℚ) := by
  rw [show 2*n-2 = 2*(n-1) by omega, ← Nat.sum_range_choose_sq,
    show n-1+1 = n by omega, Nat.cast_sum]
  simp only [dot, B, tongjunBinom, Nat.cast_mul, sq]

/-- Subtracting the diagonal determinant cancels the mixed dot products.
The two remaining coefficients are shifted Vandermonde convolutions. -/
lemma lhs (n : ℕ) (hn : 4 ≤ n) :
    det n (pre (B n)) (pre (A n)) (C n) (B n) +
    det n (inc (B n)) (inc (A n)) (C n) (B n) -
    det n (B n) (A n) (C n) (B n) =
    (Nat.choose (2*n-2) (n-3) : ℚ) * tongjunDouble n 0 -
    (Nat.choose (2*n-2) (n-1) : ℚ) * tongjunDouble n 2 := by
  have eq (a b : Row) : dot n a b = dot n (inc a) b - dot n (pre a) b := by
    rw [dot_inc]; ring
  have h2 : tongjunDouble n 2 = dot n (pre (A n)) (C n) := by
    rw [double_eq _ _ (by omega), shift n hn _ (by simp [pre])]
    simp only [dot, pre_A, Nat.sub_sub]
  have h0 : tongjunDouble n 0 = dot n (pre (B n)) (B n) := by
    rw [double_eq _ _ (by omega)]
    simp
  rw [← diag n hn, ← center n hn, h0, h2]
  unfold det
  rw [eq (A n) (C n), eq (A n) (B n), eq (B n) (C n),
    inc_A, shift_inc n hn, dot_inc n (B n) (B n), shift_pre n hn]
  ring

lemma ratio_A (n i : ℕ) (hi : i < n) :
    A n i = B n i * i / (n - (i : ℚ)) := by
  apply (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast hi.ne'))).mpr
  cases i with
  | zero => simp [A]
  | succ i =>
    rw [A, ← Nat.cast_sub (by omega : i+1 ≤ n)]
    unfold B tongjunBinom
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_succ_right_eq,
      show n-1-i = n-(i+1) by omega]

lemma ratio_C (n i : ℕ) (hi : i < n) :
    C n i = B n i * (n - 1 - (i : ℚ)) / (i + (1 : ℚ)) := by
  apply (eq_div_iff (by positivity)).mpr
  have h := congrArg (fun t : ℕ => (t : ℚ)) (Nat.choose_succ_right_eq (n-1) i)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : i ≤ n-1),
    Nat.cast_sub (by omega : 1 ≤ n)] at h
  exact h

lemma left_factor (n i j : ℕ) (h : i < j) (hj : j < n) :
    w (B n) (A n) i j =
    (n : ℚ) * (j-i : ℕ) / ((n-j : ℕ) * ((n-i : ℕ) : ℚ)) * B n j * B n i := by
  have hi := h.trans hj
  have pi : (0 : ℚ) < n - (i : ℚ) := by exact sub_pos.mpr (by exact_mod_cast hi)
  have pj : (0 : ℚ) < n - (j : ℚ) := by exact sub_pos.mpr (by exact_mod_cast hj)
  rw [w, ratio_A n j hj, ratio_A n i hi, Nat.cast_sub h.le, Nat.cast_sub hj.le, Nat.cast_sub hi.le]
  field_simp
  ring

lemma right_factor (n i j : ℕ) (h : i < j) (hj : j < n) :
    w (C n) (B n) i j =
    (n : ℚ) * (j-i : ℕ) / ((i+1 : ℕ) * ((j+1 : ℕ) : ℚ)) * B n j * B n i := by
  rw [w, ratio_C n i (h.trans hj), ratio_C n j hj, Nat.cast_sub h.le]
  push_cast
  field_simp
  ring

lemma first_sum (n : ℕ) :
    tri n (fun j k l => w (B n) (A n) j l * w (C n) (B n) k l) =
    (n : ℚ)^2 * tongjunFirst n := by
  simp only [tri, tongjunFirst, mul_sum]
  apply sum_congr rfl
  intro l hl
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hl hk hj
  rw [left_factor n j l (hj.trans hk) hl, right_factor n k l hk hl]
  simp only [B, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

lemma second_sum (n : ℕ) :
    tri n (fun j k l => w (B n) (A n) j k * w (C n) (B n) k l) =
    (n : ℚ)^2 * tongjunSecond n := by
  simp only [tri, tongjunSecond, mul_sum]
  apply sum_congr rfl
  intro l hl
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hl hk hj
  rw [left_factor n j k hj (hk.trans hl), right_factor n k l hk hl]
  simp only [B, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

lemma third_sum (n : ℕ) :
    quad n (fun j k l m => w (B n) (A n) j l * w (C n) (B n) k m) =
    (n : ℚ)^2 * tongjunThird n := by
  simp only [quad, tongjunThird, mul_sum]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro l hl
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro j hj
  simp only [mem_range] at hm hl hk hj
  rw [left_factor n j l (hj.trans hk) (hl.trans hm), right_factor n k m (hk.trans hl) hm]
  simp only [B, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

end Tongjun
