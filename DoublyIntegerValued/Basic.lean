/-
  D. Brizolis et E. G. Straus,
  « A basis for the ring of doubly integer-valued polynomials »,
  J. reine angew. Math. 286/287 (1976), 187–195.

  Partie 1 : définitions 1–3, binômes, lemme 2.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod

open Polynomial Finset

namespace BrizolisStraus

/-! ## Définitions 1 et 2 : ordre p-adique et anneau `Z_p` des rationnels p-entiers -/

/-- Définition 2 : l'anneau des rationnels p-entiers (le localisé `ℤ_(p)`). -/
def Zp (p : ℕ) [hp : Fact p.Prime] : Subring ℚ where
  carrier := {q | ¬ p ∣ q.den}
  one_mem' := by simpa using hp.out.ne_one
  zero_mem' := by simpa using hp.out.ne_one
  mul_mem' {a b} ha hb h :=
    (hp.out.dvd_mul.1 (h.trans (Rat.mul_den_dvd a b))).elim ha hb
  add_mem' {a b} ha hb h :=
    (hp.out.dvd_mul.1 (h.trans (Rat.add_den_dvd a b))).elim ha hb
  neg_mem' {a} ha := by simpa using ha

variable {p : ℕ} [hp : Fact p.Prime]

lemma mem_Zp {q : ℚ} : q ∈ Zp p ↔ ¬ p ∣ q.den := Iff.rfl

/-- La définition 2 de l'article : `Z_p = {α | ord_p α ≥ 0}`. -/
theorem mem_Zp_iff_ord_nonneg (q : ℚ) : q ∈ Zp p ↔ 0 ≤ padicValRat p q := by
  rw [mem_Zp, padicValRat_def]
  constructor
  · intro h
    rw [padicValNat.eq_zero_of_not_dvd h]
    simp
  · intro h hd
    have hnum : ¬ (p : ℤ) ∣ q.num := by
      intro hn
      have h1 : p ∣ q.num.natAbs := Int.natCast_dvd.1 hn
      have h2 := Nat.dvd_gcd h1 hd
      rw [q.reduced] at h2
      exact hp.out.one_lt.ne' (Nat.dvd_one.1 h2)
    rw [padicValInt.eq_zero_of_not_dvd hnum] at h
    have := one_le_padicValNat_of_dvd q.den_nz hd
    omega

lemma inv_natCast_mem {u : ℕ} (hu : ¬ p ∣ u) : (u : ℚ)⁻¹ ∈ Zp p := by
  have h0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; exact hu (dvd_zero p))
  rw [mem_Zp, Rat.inv_natCast_den_of_pos h0]
  exact hu

/-- Critère fondamental : `p^M * a / d` est p-entier si `p^v ∣ a` et `p^(v+M+1) ∤ d`. -/
lemma frac_mem {a : ℤ} {d v M : ℕ} (ha : (p : ℤ) ^ v ∣ a) (hd : ¬ p ^ (v + M + 1) ∣ d) :
    (p : ℚ) ^ M * ((a : ℚ) / (d : ℚ)) ∈ Zp p := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hd (dvd_zero _)
  obtain ⟨w, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd0 p hp.out.ne_one
  have hw : w ≤ v + M := by
    by_contra h
    exact hd (Dvd.dvd.mul_right (pow_dvd_pow p (by omega)) u)
  obtain ⟨a', rfl⟩ := ha
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hu0 : (u : ℚ) ≠ 0 := by
    have : u ≠ 0 := by rintro rfl; exact hu (dvd_zero p)
    exact_mod_cast this
  have e : (p : ℚ) ^ M * ((((p : ℤ) ^ v * a' : ℤ) : ℚ) / ((p ^ w * u : ℕ) : ℚ))
      = (p : ℚ) ^ (v + M - w) * (a' : ℚ) * (u : ℚ)⁻¹ := by
    have h1 : (p : ℚ) ^ (v + M - w) * (p : ℚ) ^ w = (p : ℚ) ^ M * (p : ℚ) ^ v := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    push_cast
    field_simp
    linear_combination (-(a' : ℚ)) * h1
  rw [e]
  exact mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (intCast_mem _ _)) (inv_natCast_mem hu)

/-! ## Binômes `C(x,n)`, opérateur de différence, développement de Newton -/

/-- Le polynôme binomial `C(x, n) = x(x-1)…(x-n+1)/n!`. -/
noncomputable def binom (n : ℕ) : ℚ[X] := C ((n.factorial : ℚ)⁻¹) * descPochhammer ℚ n

/-- Opérateur de différence `Δf(x) = f(x+1) - f(x)`. -/
noncomputable def Δ (f : ℚ[X]) : ℚ[X] := f.comp (X + 1) - f

/-- `comb a n = a₀ C(x,n) + a₁ C(x,n-1) + … + aₙ`. -/
noncomputable def comb (a : ℕ → ℚ) (n : ℕ) : ℚ[X] :=
  ∑ s ∈ range (n + 1), C (a s) * binom (n - s)

/-- Les coefficients `b_t` du lemme 2. -/
def Bsum (a : ℕ → ℚ) (t : ℕ) : ℚ := ∑ s ∈ range t, (-1) ^ (t - s - 1) * (a s / ((t - s : ℕ) : ℚ))

@[simp] lemma binom_zero : binom 0 = 1 := by simp [binom]

lemma binom_natDegree (n : ℕ) : (binom n).natDegree = n := by
  rw [binom, natDegree_C_mul (inv_ne_zero (by exact_mod_cast n.factorial_ne_zero)),
    descPochhammer_natDegree]

lemma binom_coeff_self (n : ℕ) : (binom n).coeff n = (n.factorial : ℚ)⁻¹ := by
  have h : (descPochhammer ℚ n).coeff n = 1 := by
    have := (monic_descPochhammer ℚ n).coeff_natDegree
    rwa [descPochhammer_natDegree] at this
  simp [binom, h]

lemma binom_eval_zero (n : ℕ) : (binom n).eval 0 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n => simp [binom, descPochhammer_succ_left]

lemma Δ_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) : Δ (∑ i ∈ s, f i) = ∑ i ∈ s, Δ (f i) := by
  simp [Δ, Polynomial.sum_comp, Finset.sum_sub_distrib]

lemma Δ_C_mul (c : ℚ) (f : ℚ[X]) : Δ (C c * f) = C c * Δ f := by
  simp [Δ, mul_sub]

lemma Δ_sub (f g : ℚ[X]) : Δ (f - g) = Δ f - Δ g := by
  simp only [Δ, sub_comp]; ring

@[simp] lemma Δ_C (c : ℚ) : Δ (C c) = 0 := by simp [Δ]

lemma descPochhammer_comp_add_one (n : ℕ) :
    (descPochhammer ℚ (n + 1)).comp (X + 1) = (X + 1) * descPochhammer ℚ n := by
  rw [descPochhammer_succ_left, mul_comp, X_comp, comp_assoc]
  simp

lemma Δ_binom_succ (n : ℕ) : Δ (binom (n + 1)) = binom n := by
  have h1 : Δ (descPochhammer ℚ (n + 1)) = C ((n : ℚ) + 1) * descPochhammer ℚ n := by
    rw [Δ, descPochhammer_comp_add_one, descPochhammer_succ_right, map_add, map_one,
      C_eq_natCast]
    ring
  rw [binom, Δ_C_mul, h1, ← mul_assoc, ← C_mul, binom]
  congr 2
  rw [Nat.factorial_succ]
  push_cast
  have : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

lemma eq_of_Δ {f g : ℚ[X]} (h : Δ f = Δ g) (h0 : f.eval 0 = g.eval 0) : f = g := by
  have key : ∀ n : ℕ, (f - g).eval (n : ℚ) = 0 := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have := congrArg (eval (n : ℚ)) h
      simp only [Δ, eval_sub, eval_comp, eval_add, eval_X, eval_one] at this
      simp only [eval_sub] at ih ⊢
      push_cast
      linarith
  apply sub_eq_zero.1
  apply eq_zero_of_infinite_isRoot
  exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ))
    Nat.cast_injective key

lemma Δ_derivative (f : ℚ[X]) : Δ (derivative f) = derivative (Δ f) := by
  simp [Δ, derivative_comp]

lemma comb_zero (a : ℕ → ℚ) : comb a 0 = C (a 0) := by simp [comb]

lemma comb_eval_zero (a : ℕ → ℚ) (n : ℕ) : (comb a n).eval 0 = a n := by
  rw [comb, eval_finsetSum, Finset.sum_eq_single n]
  · simp
  · intro s hs hne
    have : n - s ≠ 0 := by rw [mem_range] at hs; omega
    simp [binom_eval_zero, this]
  · simp

lemma Δ_comb_succ (a : ℕ → ℚ) (n : ℕ) : Δ (comb a (n + 1)) = comb a n := by
  rw [comb, Δ_sum, sum_range_succ, comb]
  have : Δ (C (a (n + 1)) * binom (n + 1 - (n + 1))) = 0 := by simp [Δ_C_mul, Δ]
  rw [this, add_zero]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  rw [Δ_C_mul, show n + 1 - s = (n - s) + 1 by omega, Δ_binom_succ]

lemma derivative_binom_succ_eval_zero (m : ℕ) :
    (derivative (binom (m + 1))).eval 0 = (-1) ^ m / ((m : ℚ) + 1) := by
  have h1 : (derivative (descPochhammer ℚ (m + 1))).eval 0 = (descPochhammer ℚ m).eval (-1) := by
    rw [descPochhammer_succ_left, derivative_mul]
    simp [eval_comp]
  have h2 : ∀ k : ℕ, (descPochhammer ℚ k).eval (-1) = (-1) ^ k * (k.factorial : ℚ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_eval, ih, pow_succ, Nat.factorial_succ]
      push_cast; ring
  rw [binom, derivative_C_mul, eval_mul, eval_C, h1, h2, Nat.factorial_succ]
  push_cast
  have : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  field_simp

lemma derivative_comb_eval_zero (a : ℕ → ℚ) (n : ℕ) :
    (derivative (comb a n)).eval 0 = Bsum a n := by
  rw [comb, derivative_sum, eval_finsetSum, sum_range_succ, Bsum]
  have : eval 0 (derivative (C (a n) * binom (n - n))) = 0 := by simp
  rw [this, add_zero]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  obtain ⟨m, hm⟩ : ∃ m, n - s = m + 1 := ⟨n - s - 1, by omega⟩
  rw [derivative_C_mul, eval_mul, eval_C, hm, derivative_binom_succ_eval_zero,
    Nat.add_sub_cancel]
  push_cast; ring

/-- **Lemme 2** : formule de la dérivée dans la base des binômes. -/
theorem lemma2 (a : ℕ → ℚ) (n : ℕ) :
    derivative (comb a n) = ∑ t ∈ Ico 1 (n + 1), C (Bsum a t) * binom (n - t) := by
  induction n with
  | zero => simp [comb_zero]
  | succ n ih =>
    apply eq_of_Δ
    · rw [Δ_derivative, Δ_comb_succ, ih, Δ_sum, sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
      have : Δ (C (Bsum a (n + 1)) * binom (n + 1 - (n + 1))) = 0 := by simp [Δ_C_mul, Δ]
      rw [this, add_zero]
      refine sum_congr rfl fun t ht => ?_
      rw [mem_Ico] at ht
      rw [Δ_C_mul, show n + 1 - t = (n - t) + 1 by omega, Δ_binom_succ]
    · rw [derivative_comb_eval_zero, eval_finsetSum, sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
      rw [sum_eq_zero, zero_add]
      · simp
      · intro t ht
        rw [mem_Ico] at ht
        have : n + 1 - t ≠ 0 := by omega
        simp [binom_eval_zero, this]

/-! ## Définition 3 : les anneaux `R_p^k`, `R_p^1` et `R^1` -/

/-- **Définition 3** : `R_p^k`, polynômes dont les dérivées d'ordre `≤ k` sont p-entières sur ℤ. -/
def Rpk (p : ℕ) [Fact p.Prime] (k : ℕ) : Subring ℚ[X] where
  carrier := {f | ∀ j ≤ k, ∀ x : ℤ, (derivative^[j] f).eval (x : ℚ) ∈ Zp p}
  zero_mem' j _ x := by simp [iterate_derivative_zero]
  one_mem' j _ x := by
    cases j with
    | zero => simp
    | succ j => rw [iterate_derivative_one (Nat.succ_pos j)]; simp
  add_mem' {f g} hf hg j hj x := by
    rw [iterate_map_add, eval_add]; exact add_mem (hf j hj x) (hg j hj x)
  neg_mem' {f} hf j hj x := by
    rw [iterate_derivative_neg, eval_neg]; exact neg_mem (hf j hj x)
  mul_mem' {f g} hf hg j hj x := by
    rw [iterate_derivative_mul, eval_finsetSum]
    refine sum_mem fun i hi => ?_
    rw [nsmul_eq_mul, eval_mul, eval_mul, eval_natCast]
    exact mul_mem (natCast_mem _ _) (mul_mem (hf _ (by omega) x)
      (hg _ (by rw [mem_range] at hi; omega) x))

lemma mem_R1_iff (f : ℚ[X]) : f ∈ Rpk p 1 ↔
    (∀ x : ℤ, f.eval (x : ℚ) ∈ Zp p) ∧ (∀ x : ℤ, (derivative f).eval (x : ℚ) ∈ Zp p) := by
  constructor
  · intro h
    exact ⟨h 0 (by omega), h 1 le_rfl⟩
  · rintro ⟨h0, h1⟩ j hj x
    interval_cases j
    · exact h0 x
    · exact h1 x

/-- `R_p^1` vu comme `Z_p`-module. -/
noncomputable def R1p (p : ℕ) [Fact p.Prime] : Submodule (Zp p) ℚ[X] where
  carrier := Rpk p 1
  zero_mem' := zero_mem (Rpk p 1)
  add_mem' := add_mem
  smul_mem' c f hf j hj x := by
    change (derivative^[j] ((c : ℚ) • f)).eval (x : ℚ) ∈ Zp p
    rw [iterate_derivative_smul, eval_smul, smul_eq_mul]
    exact mul_mem c.2 (hf j hj x)

/-- La relation (1) : `R^1 = ⋂_p R_p^1`. On le définit ici directement sur `ℤ`. -/
noncomputable def R1 : Submodule ℤ ℚ[X] where
  carrier := {f | (∀ x : ℤ, f.eval (x : ℚ) ∈ (Int.castRingHom ℚ).range) ∧
    (∀ x : ℤ, (derivative f).eval (x : ℚ) ∈ (Int.castRingHom ℚ).range)}
  zero_mem' := by
    constructor <;> intro x <;> simp
  add_mem' {f g} hf hg := by
    constructor <;> intro x
    · rw [eval_add]; exact add_mem (hf.1 x) (hg.1 x)
    · rw [derivative_add, eval_add]; exact add_mem (hf.2 x) (hg.2 x)
  smul_mem' c f hf := by
    constructor <;> intro x
    · rw [eval_smul]; exact zsmul_mem (hf.1 x) c
    · rw [derivative_smul, eval_smul]; exact zsmul_mem (hf.2 x) c

/-- Un rationnel est entier ssi il est p-entier pour tout premier p : `⋂ Z_p = ℤ`. -/
lemma mem_int_iff (q : ℚ) :
    q ∈ (Int.castRingHom ℚ).range ↔ ∀ (p : ℕ) [Fact p.Prime], q ∈ Zp p := by
  constructor
  · rintro ⟨z, rfl⟩ p _
    exact intCast_mem (Zp p) z
  · intro h
    have : q.den = 1 := by
      by_contra hne
      obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hne
      haveI : Fact r.Prime := ⟨hr⟩
      exact h r hd
    exact ⟨q.num, Rat.coe_int_num_of_den_eq_one this⟩

theorem mem_R1_iff_forall (f : ℚ[X]) :
    f ∈ R1 ↔ ∀ (p : ℕ) [Fact p.Prime], f ∈ Rpk p 1 := by
  change (_ ∧ _) ↔ _
  simp only [mem_R1_iff, mem_int_iff]
  constructor
  · intro h p _
    exact ⟨fun x => h.1 x p, fun x => h.2 x p⟩
  · intro h
    exact ⟨fun x p _ => (h p).1 x, fun x p _ => (h p).2 x⟩

/-! ## Caractérisation de l'appartenance à `R_p^1` par les coefficients -/

lemma binom_eval_int (n : ℕ) (x : ℤ) : (binom n).eval (x : ℚ) ∈ (Int.castRingHom ℚ).range := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have step : ∀ y : ℤ, (binom (n+1)).eval ((y + 1 : ℤ) : ℚ)
        = (binom (n+1)).eval (y : ℚ) + (binom n).eval (y : ℚ) := by
      intro y
      have := congrArg (eval (y : ℚ)) (Δ_binom_succ n)
      simp only [Δ, eval_sub, eval_comp, eval_add, eval_X, eval_one] at this
      push_cast
      linarith
    induction x using Int.induction_on with
    | zero => simp [binom_eval_zero]
    | succ i hi => rw [step]; exact add_mem hi (ih _)
    | pred i hi =>
      have := step (-(i:ℤ) - 1)
      rw [sub_add_cancel] at this
      rw [this] at hi
      simpa using sub_mem hi (ih (-(i:ℤ) - 1))

lemma binom_eval_mem (n : ℕ) (x : ℤ) : (binom n).eval (x : ℚ) ∈ Zp p :=
  (mem_int_iff _).1 (binom_eval_int n x) p

lemma values_comb_iff (a : ℕ → ℚ) (n : ℕ) :
    (∀ x : ℤ, (comb a n).eval (x : ℚ) ∈ Zp p) ↔ ∀ s ≤ n, a s ∈ Zp p := by
  constructor
  · induction n with
    | zero =>
      intro h s hs
      obtain rfl : s = 0 := by omega
      simpa [comb_zero] using h 0
    | succ n ih =>
      intro h s hs
      rcases Nat.lt_or_ge s (n+1) with h' | h'
      · refine ih (fun x => ?_) s (by omega)
        rw [← Δ_comb_succ]
        simp only [Δ, eval_sub, eval_comp, eval_add, eval_X, eval_one]
        refine sub_mem ?_ (h x)
        exact_mod_cast h (x+1)
      · obtain rfl : s = n + 1 := by omega
        have := h 0
        rwa [Int.cast_zero, comb_eval_zero] at this
  · intro h x
    rw [comb, eval_finsetSum]
    refine sum_mem fun s hs => ?_
    rw [eval_mul, eval_C]
    exact mul_mem (h s (by rw [mem_range] at hs; omega)) (binom_eval_mem _ _)

/-- Conditions sur les coefficients caractérisant `comb a n ∈ R_p^1`. -/
def Adm (p : ℕ) [Fact p.Prime] (a : ℕ → ℚ) (n : ℕ) : Prop :=
  (∀ s ≤ n, a s ∈ Zp p) ∧ (∀ t ≤ n, Bsum a t ∈ Zp p)

@[simp] lemma Bsum_zero (a : ℕ → ℚ) : Bsum a 0 = 0 := by simp [Bsum]

lemma derivative_comb_succ (a : ℕ → ℚ) (m : ℕ) :
    derivative (comb a (m + 1)) = comb (fun s => Bsum a (s + 1)) m := by
  rw [lemma2, comb, sum_Ico_eq_sum_range]
  refine sum_congr rfl fun s _ => ?_
  rw [Nat.add_comm 1 s, Nat.add_sub_add_right]

lemma comb_mem_R1p_iff (a : ℕ → ℚ) (n : ℕ) : comb a n ∈ Rpk p 1 ↔ Adm p a n := by
  rw [mem_R1_iff, values_comb_iff, Adm]
  refine and_congr_right fun _ => ?_
  cases n with
  | zero =>
    constructor
    · intro _ t ht
      obtain rfl : t = 0 := by omega
      simp
    · intro _ x
      simp [comb_zero]
  | succ m =>
    rw [derivative_comb_succ, values_comb_iff]
    constructor
    · intro h t ht
      cases t with
      | zero => simp
      | succ t => exact h t (by omega)
    · intro h s hs
      exact h (s + 1) (by omega)

end BrizolisStraus
