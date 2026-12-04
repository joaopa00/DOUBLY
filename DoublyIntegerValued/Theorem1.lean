/-
  Partie 2 : λ_k, μ_{k,t}, lemmes 4 et 5, construction des suites a^(k).
-/
import DoublyIntegerValued.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.Int.Basic

open Polynomial Finset

namespace BrizolisStraus

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Les nombres `λ_k` et `μ_{k,t}` -/

/-- `λ_k = k p^k - (k-1) p^{k-1}` (et `λ_0 = 0`). -/
def lam (p k : ℕ) : ℕ := k * p ^ k - (k - 1) * p ^ (k - 1)

/-- `μ_{k,t} = (k+1-t)(p^{k+1} - p^k)`. -/
def mu (p k t : ℕ) : ℕ := (k + 1 - t) * (p ^ (k + 1) - p ^ k)

@[simp] lemma lam_zero (p : ℕ) : lam p 0 = 0 := by simp [lam]

lemma lam_succ_cast (hp1 : 1 ≤ p) (k : ℕ) :
    (lam p (k+1) : ℤ) = (p:ℤ)^k * (((k:ℤ)+1) * ((p:ℤ)-1) + 1) := by
  have h : k * p ^ k ≤ (k+1) * p ^ (k+1) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hp1 (by omega))
  rw [lam, Nat.add_sub_cancel, Nat.cast_sub h]
  push_cast; ring

lemma mu_cast (hp1 : 1 ≤ p) {k t : ℕ} (ht : t ≤ k+1) :
    (mu p k t : ℤ) = ((k:ℤ)+1-t) * ((p:ℤ)^k * ((p:ℤ)-1)) := by
  have h : p ^ k ≤ p ^ (k+1) := Nat.pow_le_pow_right hp1 (by omega)
  rw [mu, Nat.cast_mul, Nat.cast_sub ht, Nat.cast_sub h]
  push_cast; ring

lemma lam_one (p : ℕ) : lam p 1 = p := by simp [lam]

include hp in
lemma one_le_p : 1 ≤ p := hp.out.one_lt.le

lemma lt_lam_succ (k : ℕ) : k < lam p (k+1) := by
  have h2 : (2:ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  have h1 : (1:ℤ) ≤ (p:ℤ)^k := one_le_pow₀ (by omega)
  have : (k:ℤ) < (lam p (k+1) : ℤ) := by
    rw [lam_succ_cast one_le_p]
    have : (k:ℤ) + 2 ≤ ((k:ℤ)+1) * ((p:ℤ)-1) + 1 := by nlinarith
    nlinarith
  exact_mod_cast this

lemma p_mul_lam_lt (k : ℕ) : p * lam p (k+1) < lam p (k+2) := by
  have h2 : (2:ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  have h1 : (0:ℤ) < (p:ℤ)^(k+1) := pow_pos (by omega) _
  have : (p:ℤ) * (lam p (k+1) : ℤ) < (lam p (k+2) : ℤ) := by
    rw [lam_succ_cast one_le_p, lam_succ_cast one_le_p]
    have e : (p:ℤ)^(k+1) * ((((k+1:ℕ):ℤ)+1) * ((p:ℤ)-1) + 1)
        = (p:ℤ) * ((p:ℤ)^k * (((k:ℤ)+1) * ((p:ℤ)-1) + 1)) + (p:ℤ)^(k+1) * ((p:ℤ)-1) := by
      push_cast; ring
    rw [e]
    have : (0:ℤ) < (p:ℤ)^(k+1) * ((p:ℤ)-1) := mul_pos h1 (by omega)
    omega
  exact_mod_cast this

lemma lam_lt_succ (k : ℕ) : lam p k < lam p (k+1) := by
  cases k with
  | zero => simp [lam_one, hp.out.pos]
  | succ k =>
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hp.out.pos) (p_mul_lam_lt k)

lemma lam_strictMono : StrictMono (lam p) := strictMono_nat_of_lt_succ lam_lt_succ

lemma lam_mono {i k : ℕ} (h : i ≤ k) : lam p i ≤ lam p k := lam_strictMono.monotone h

lemma p_dvd_lam (k : ℕ) : p ∣ lam p (k+1) := by
  cases k with
  | zero => simp [lam_one]
  | succ k =>
    rw [← Int.natCast_dvd_natCast, lam_succ_cast one_le_p]
    exact Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _

/-- L'entier `k(p,n)` tel que `λ_k ≤ n < λ_{k+1}`. -/
def kidx (p n : ℕ) : ℕ := Nat.findGreatest (fun k => lam p k ≤ n) n

lemma lam_kidx_le (n : ℕ) : lam p (kidx p n) ≤ n :=
  Nat.findGreatest_spec (P := fun k => lam p k ≤ n) (m := 0) (Nat.zero_le n) (by simp)

lemma lt_lam_kidx_succ (n : ℕ) : n < lam p (kidx p n + 1) := by
  by_contra h
  have h' : lam p (kidx p n + 1) ≤ n := by omega
  have h1 := lt_lam_succ (p := p) (kidx p n)
  exact Nat.findGreatest_is_greatest (P := fun k => lam p k ≤ n) (Nat.lt_succ_self _)
    (by omega : kidx p n + 1 ≤ n) h'

lemma le_kidx {n k : ℕ} (h : lam p k ≤ n) : k ≤ kidx p n := by
  by_contra hc
  have := lam_mono (p := p) (show kidx p n + 1 ≤ k by omega)
  have := lt_lam_kidx_succ (p := p) n
  omega

lemma kidx_eq {n k : ℕ} (h1 : lam p k ≤ n) (h2 : n < lam p (k+1)) : kidx p n = k := by
  refine le_antisymm ?_ (le_kidx h1)
  by_contra hc
  have := lam_mono (p := p) (show k + 1 ≤ kidx p n by omega)
  have := lam_kidx_le (p := p) n
  omega

/-! ## La condition (ii) et les estimations p-adiques (équations (5) et (7)) -/

/-- Condition (ii) du théorème 1. -/
def Cond2 (p k : ℕ) (a : ℕ → ℤ) : Prop :=
  (∀ t ≤ k, ∀ s < mu p k t, (p:ℤ)^t ∣ a s) ∧ ¬ (p:ℤ) ∣ a (mu p k 1)

/-- Chaque terme `a_s/(N-s)`, sauf le terme exceptionnel, a un ordre `≥ -k`. -/
lemma term_mem {k : ℕ} {a : ℕ → ℤ} (h : Cond2 p k a) {N s : ℕ} (hN : N ≤ lam p (k+1))
    (hs : s < N) (hex : s ≠ mu p k 1 ∨ N < lam p (k+1)) :
    (p:ℚ)^k * ((a s : ℚ) / ((N - s : ℕ) : ℚ)) ∈ Zp p := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hq : (1:ℤ) ≤ (p:ℤ) - 1 := by omega
  have hP : (0:ℤ) < (p:ℤ)^k := pow_pos (by omega) _
  have hlam := lam_succ_cast (p := p) one_le_p k
  have hmu1 := mu_cast (p := p) one_le_p (k := k) (t := 1) (by omega)
  have hsub : (lam p (k+1) : ℤ) - mu p k 1 = (p:ℤ)^(k+1) := by
    rw [hlam, hmu1]; push_cast; ring
  -- critère : il suffit de trouver `v` avec `p^v ∣ a s` et `N - s < p^(v+k+1)`
  suffices ∃ v, (p:ℤ)^v ∣ a s ∧ N - s < p^(v+k+1) by
    obtain ⟨v, hv, hlt⟩ := this
    exact frac_mem hv (Nat.not_dvd_of_pos_of_lt (by omega) hlt)
  rcases Nat.lt_or_ge s (mu p k 1) with hlt | hge
  · -- cas `s < μ_{k,1}`
    set w : ℕ := p^(k+1) - p^k with hw
    have hmu : ∀ t, mu p k t = (k+1-t) * w := fun t => rfl
    rw [hmu, Nat.add_sub_cancel] at hlt
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero] at hlt; omega
      · exact h0
    set j := s / w with hj
    have hjk : j < k := (Nat.div_lt_iff_lt_mul hw0).2 hlt
    have hjs : j * w ≤ s := Nat.div_mul_le_self s w
    have hsj : s < (j+1) * w := by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hw0
    clear_value j
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hjk.le
    refine ⟨t, h.1 t (by omega) s ?_, ?_⟩
    · rw [hmu, show k + 1 - t = j + 1 by omega]; exact hsj
    · have hwc : (w:ℤ) = (p:ℤ)^k * ((p:ℤ)-1) := by
        rw [hw, Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega))]
        push_cast; ring
      have htp : t + 1 ≤ p ^ t := Nat.lt_pow_self hp.out.one_lt
      have key : (N:ℤ) - s < (p:ℤ)^(t+k+1) := by
        have h1 : (N:ℤ) - s ≤ (lam p (k+1) : ℤ) - (j:ℤ) * w := by
          have : ((j * w : ℕ) : ℤ) ≤ s := by exact_mod_cast hjs
          push_cast at this
          have : (N:ℤ) ≤ lam p (k+1) := by exact_mod_cast hN
          omega
        have h2 : (lam p (k+1) : ℤ) - (j:ℤ) * w = (p:ℤ)^k * (((t:ℤ)+1) * ((p:ℤ)-1) + 1) := by
          have : (k:ℤ) = j + t := by exact_mod_cast ht
          rw [hlam, hwc, this]; ring
        have h3 : ((t:ℤ)+1) * ((p:ℤ)-1) + 1 < ((t:ℤ)+1) * p := by nlinarith
        have h4 : ((t:ℤ)+1) * p ≤ (p:ℤ)^t * p := by
          have : (t:ℤ)+1 ≤ (p:ℤ)^t := by exact_mod_cast htp
          exact mul_le_mul_of_nonneg_right this (by omega)
        calc (N:ℤ) - s ≤ (p:ℤ)^k * (((t:ℤ)+1) * ((p:ℤ)-1) + 1) := h2 ▸ h1
          _ < (p:ℤ)^k * ((p:ℤ)^t * p) := mul_lt_mul_of_pos_left (lt_of_lt_of_le h3 h4) hP
          _ = (p:ℤ)^(t+k+1) := by rw [pow_succ, pow_add]; ring
      have : ((N - s : ℕ) : ℤ) < ((p^(t+k+1) : ℕ) : ℤ) := by
        rw [Nat.cast_sub hs.le]; push_cast; exact key
      exact_mod_cast this
  · -- cas `s ≥ μ_{k,1}`
    refine ⟨0, by simp, ?_⟩
    rw [Nat.zero_add]
    have : ((N - s : ℕ) : ℤ) < ((p^(k+1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hs.le]; push_cast
      rcases hex with hne | hlt
      · omega
      · omega
    exact_mod_cast this

lemma Bsum_mem_of_cond2 {k : ℕ} {a : ℕ → ℤ} (h : Cond2 p k a) {N : ℕ} (hN : N < lam p (k+1)) :
    (p:ℚ)^k * Bsum (fun s => (a s : ℚ)) N ∈ Zp p := by
  rw [Bsum, mul_sum]
  refine sum_mem fun s hs => ?_
  rw [mem_range] at hs
  rw [mul_left_comm]
  exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (term_mem h hN.le hs (Or.inr hN))

/-- `w` est une unité de `Z_p`, c'est-à-dire `ord_p w = 0`. -/
def IsPUnit (p : ℕ) [Fact p.Prime] (w : ℚ) : Prop := w ∈ Zp p ∧ w / p ∉ Zp p

lemma int_div_p_mem_iff (z : ℤ) : (z:ℚ) / p ∈ Zp p ↔ (p:ℤ) ∣ z := by
  constructor
  · intro h
    by_contra hz
    apply (show (1:ℚ)/p ∉ Zp p by
      rw [mem_Zp, one_div, Rat.inv_natCast_den_of_pos hp.out.pos]; simp)
    have hco : IsCoprime (p:ℤ) z :=
      (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp.out)).2 hz
    obtain ⟨u, v, huv⟩ := hco
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have : (1:ℚ)/p = (u:ℚ) + (v:ℚ) * ((z:ℚ)/p) := by
      have : (u:ℚ) * p + v * z = 1 := by exact_mod_cast huv
      field_simp
      linear_combination -this
    rw [this]
    exact add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) h)
  · rintro ⟨c, rfl⟩
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    push_cast
    rw [mul_div_cancel_left₀ _ hp0]
    exact intCast_mem _ _

/-- L'ordre de `B_{λ_{k+1}}` est exactement `-(k+1)` : `p^{k+1} B` est une unité. -/
lemma Bsum_lam_unit {k : ℕ} {a : ℕ → ℤ} (h : Cond2 p k a) :
    IsPUnit p ((p:ℚ)^(k+1) * Bsum (fun s => (a s : ℚ)) (lam p (k+1))) := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  set N := lam p (k+1) with hN
  set m := mu p k 1 with hm
  have hmN : (N:ℤ) - m = (p:ℤ)^(k+1) := by
    rw [hN, hm, lam_succ_cast one_le_p, mu_cast one_le_p (by omega)]; push_cast; ring
  have hlt : m < N := by
    have : (0:ℤ) < (p:ℤ)^(k+1) := pow_pos (by exact_mod_cast hp.out.pos) _
    omega
  have hsubQ : ((N - m : ℕ) : ℚ) = (p:ℚ)^(k+1) := by
    have : ((N - m : ℕ) : ℤ) = (p:ℤ)^(k+1) := by rw [Nat.cast_sub hlt.le]; exact hmN
    exact_mod_cast this
  set R : ℚ := ∑ s ∈ (range N).erase m, (-1) ^ (N - s - 1) * ((a s : ℚ) / ((N - s : ℕ) : ℚ))
    with hR
  have hRm : (p:ℚ)^k * R ∈ Zp p := by
    rw [hR, mul_sum]
    refine sum_mem fun s hs => ?_
    rw [mem_erase, mem_range] at hs
    rw [mul_left_comm]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (term_mem h le_rfl hs.2 (Or.inl hs.1))
  set e : ℚ := (-1) ^ (N - m - 1) with he
  have hB : (p:ℚ)^(k+1) * Bsum (fun s => (a s : ℚ)) N = e * (a m : ℚ) + p * ((p:ℚ)^k * R) := by
    rw [Bsum, ← add_sum_erase _ _ (mem_range.2 hlt), ← hR, ← he, hsubQ]
    field_simp
    ring
  have heZ : e ∈ Zp p := pow_mem (neg_mem (one_mem _)) _
  rw [hB]
  refine ⟨add_mem (mul_mem heZ (intCast_mem _ _)) (mul_mem (natCast_mem _ _) hRm), fun hc => ?_⟩
  apply h.2
  rw [← hm, ← int_div_p_mem_iff]
  have h2 : e * e = 1 := by rw [he, ← mul_pow]; simp
  have : (a m : ℚ) / p
      = e * ((e * (a m : ℚ) + p * ((p:ℚ)^k * R)) / p) - e * ((p:ℚ)^k * R) := by
    field_simp
    linear_combination (-(a m : ℚ)) * h2
  rw [this]
  exact sub_mem (mul_mem heZ hc) (mul_mem heZ hRm)

/-! ## Décalages et la suite `g` (lemme 4) -/

/-- Décalage : `(shift j c) s = c (s - j)` si `j ≤ s`, `0` sinon. -/
def shift {α : Type*} [Zero α] (j : ℕ) (c : ℕ → α) : ℕ → α := fun s => if j ≤ s then c (s - j) else 0

lemma Bsum_shift (j : ℕ) (c : ℕ → ℚ) (t : ℕ) : Bsum (shift j c) t = Bsum c (t - j) := by
  rcases Nat.lt_or_ge t j with h | h
  · rw [Nat.sub_eq_zero_of_le h.le, Bsum_zero, Bsum]
    refine sum_eq_zero fun s hs => ?_
    rw [mem_range] at hs
    rw [shift, if_neg (by omega)]; simp
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, Bsum, Bsum, sum_range_add, sum_eq_zero, zero_add]
    · refine sum_congr rfl fun s _ => ?_
      rw [Nat.add_sub_add_left, shift, if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    · intro s hs
      rw [mem_range] at hs
      rw [shift, if_neg (by omega)]; simp

lemma Bsum_add (a b : ℕ → ℚ) (t : ℕ) : Bsum (fun s => a s + b s) t = Bsum a t + Bsum b t := by
  simp only [Bsum, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by ring

lemma Bsum_const_mul (c : ℚ) (a : ℕ → ℚ) (t : ℕ) : Bsum (fun s => c * a s) t = c * Bsum a t := by
  simp only [Bsum, mul_sum]
  exact sum_congr rfl fun s _ => by ring

lemma Bsum_sum {ι : Type*} (I : Finset ι) (a : ι → ℕ → ℚ) (t : ℕ) :
    Bsum (fun s => ∑ i ∈ I, a i s) t = ∑ i ∈ I, Bsum (a i) t := by
  simp only [Bsum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => by rw [sum_div, mul_sum]

lemma Bsum_congr {a b : ℕ → ℚ} {t : ℕ} (h : ∀ s < t, a s = b s) : Bsum a t = Bsum b t :=
  sum_congr rfl fun s hs => by rw [h s (mem_range.1 hs)]

lemma sum_range_mul_of_dvd {α : Type*} [AddCommMonoid α] {q : ℕ} (hq : 0 < q) (N : ℕ) (f : ℕ → α)
    (hf : ∀ s, ¬ q ∣ s → f s = 0) : ∑ s ∈ range (q * N), f s = ∑ r ∈ range N, f (q * r) := by
  rw [← sum_image (g := fun r => q * r) (f := f)
    (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hq h)]
  symm
  refine sum_subset (fun s hs => ?_) (fun s hs hn => hf s fun ⟨r, hr⟩ => hn ?_)
  · obtain ⟨r, hr, rfl⟩ := mem_image.1 hs
    exact mem_range.2 (Nat.mul_lt_mul_of_pos_left (mem_range.1 hr) hq)
  · rw [mem_range, hr] at hs
    exact mem_image.2 ⟨r, mem_range.2 (Nat.lt_of_mul_lt_mul_left hs), hr.symm⟩

/-- La suite des coefficients de `g_{k+1,n}` : `ā_{ps} = p a_s`, `ā_s = 0` si `p ∤ s`. -/
def gseq (p : ℕ) (a : ℕ → ℤ) : ℕ → ℤ := fun s => if p ∣ s then (p:ℤ) * a (s / p) else 0

lemma gseq_mul (a : ℕ → ℤ) (r : ℕ) : gseq p a (p * r) = p * a r := by
  rw [gseq, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.out.pos]

lemma gseq_of_not_dvd (a : ℕ → ℤ) {s : ℕ} (h : ¬ p ∣ s) : gseq p a s = 0 := if_neg h

/-- Les propriétés d'une suite `a^(k)` : (i), (ii), (iv), degrés, et intégralité. -/
structure Good (p : ℕ) [Fact p.Prime] (k : ℕ) (a : ℕ → ℤ) : Prop where
  lead : a 0 = (p:ℤ)^k
  supp : ∀ s, lam p (k+1) ≤ s → a s = 0
  cond2 : Cond2 p k a
  integ : ∀ t < lam p (k+1), Bsum (fun s => (a s : ℚ)) t ∈ Zp p
  sparse : ∀ s, ¬ p ∣ s → a s = 0

/-- L'identité (6) : `b̄_{p²u} = b^{(k)}_{pu}`. -/
lemma eq6 {a : ℕ → ℤ} (hsp : ∀ s, ¬ p ∣ s → a s = 0) (u : ℕ) :
    Bsum (fun s => (gseq p a s : ℚ)) (p * (p * u)) = Bsum (fun s => (a s : ℚ)) (p * u) := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [Bsum, sum_range_mul_of_dvd hp.out.pos, Bsum]
  · refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    simp only [gseq_mul]
    by_cases hr0 : a r = 0
    · simp [hr0]
    have hpr : p ∣ r := by_contra fun h => hr0 (hsp r h)
    have hm : p ∣ p * u - r := Nat.dvd_sub (dvd_mul_right _ _) hpr
    have hm0 : 0 < p * u - r := by omega
    rw [← Nat.mul_sub]
    set m := p * u - r with hmdef
    have hsign : (-1:ℚ) ^ (p * m - 1) = (-1) ^ (m - 1) := by
      have hpm : 0 < p * m := Nat.mul_pos hp.out.pos hm0
      have : Even (p * m) ↔ Even m := by
        rw [Nat.even_mul]
        constructor
        · rintro (h | h)
          · have : p = 2 := (Nat.Prime.even_iff hp.out).1 h
            rw [even_iff_two_dvd, ← this]; exact hm
          · exact h
        · exact Or.inr
      rcases Nat.even_or_odd m with he | ho
      · rw [Odd.neg_one_pow (Nat.Even.sub_odd hpm (this.2 he) odd_one),
          Odd.neg_one_pow (Nat.Even.sub_odd hm0 he odd_one)]
      · have ho' : Odd (p * m) := by
          rw [← Nat.not_even_iff_odd, this, Nat.not_even_iff_odd]; exact ho
        rw [Even.neg_one_pow (Nat.Odd.sub_odd ho' odd_one),
          Even.neg_one_pow (Nat.Odd.sub_odd ho odd_one)]
    rw [hsign]
    have hmQ : (m:ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
    push_cast
    field_simp
  · intro s hs
    simp [gseq_of_not_dvd a hs]

/-- **Lemme 4** (forme coefficients) : `b̄_t ∈ Z_p` pour `t < p λ_{k+1}`. -/
lemma Bsum_gseq_mem {k : ℕ} {a : ℕ → ℤ} (h : Good p k a) {t : ℕ} (ht : t < p * lam p (k+1)) :
    Bsum (fun s => (gseq p a s : ℚ)) t ∈ Zp p := by
  by_cases hd : p * p ∣ t
  · obtain ⟨u, rfl⟩ := hd
    rw [mul_assoc] at ht ⊢
    rw [eq6 h.sparse]
    exact h.integ _ (Nat.lt_of_mul_lt_mul_left ht)
  · rw [Bsum]
    refine sum_mem fun s hs => mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_
    rw [mem_range] at hs
    by_cases hs1 : p ∣ s
    swap
    · simp [gseq_of_not_dvd a hs1]
    obtain ⟨r, rfl⟩ := hs1
    rw [gseq_mul]
    by_cases hr : p ∣ r
    swap
    · simp [h.sparse r hr]
    have hnd : ¬ p ^ (1 + 0 + 1) ∣ t - p * r := by
      intro hc
      apply hd
      rw [show 1 + 0 + 1 = 2 from rfl, pow_two] at hc
      have := Nat.dvd_add hc (Nat.mul_dvd_mul_left p hr)
      rwa [Nat.sub_add_cancel hs.le] at this
    have := frac_mem (p := p) (a := (p:ℤ) * a r) (d := t - p * r) (v := 1) (M := 0)
      (by rw [pow_one]; exact dvd_mul_right _ _) hnd
    simpa using this

/-- La valeur en `t = p λ_{k+1}` : `b̄_{pλ} = b^{(k)}_λ`. -/
lemma Bsum_gseq_top {k : ℕ} {a : ℕ → ℤ} (h : Good p k a) :
    Bsum (fun s => (gseq p a s : ℚ)) (p * lam p (k+1))
      = Bsum (fun s => (a s : ℚ)) (lam p (k+1)) := by
  obtain ⟨u, hu⟩ := p_dvd_lam (p := p) k
  rw [hu, eq6 h.sparse]

/-! ## Construction de l'intervalle `F_{k+1}` (lemme 5 et fin de la preuve) -/

/-- L'ensemble des décalages `j` autorisés pour le bloc `i` dans la construction de `a^(k+1)`. -/
def J (p k i : ℕ) : Finset ℕ := Ico (p * lam p (k+1) - lam p (i+1)) (lam p (k+2) - lam p (i+1))

/-- La suite `g + Σ_i Σ_j d_{ij} (a^(i) décalée de j)`. -/
def build (p k : ℕ) (A : ℕ → ℕ → ℤ) (d : ℕ → ℕ → ℤ) : ℕ → ℤ := fun s =>
  gseq p (A k) s + ∑ i ∈ range (k+1), ∑ j ∈ J p k i, d i j * shift j (A i) s

/-- Les contraintes sur les `d_{ij}`. -/
structure Dok (p k : ℕ) (d : ℕ → ℕ → ℤ) : Prop where
  special : d k ((p-1) * lam p (k+1)) = -1
  dvd : ∀ i ≤ k, ∀ j, d i j ≠ 0 → p ∣ j

lemma pred_mul_add (n : ℕ) : (p-1) * n + n = p * n := by
  have := hp.out.pos
  rw [← Nat.succ_mul]; congr 2; omega

lemma special_mem_J (k : ℕ) : (p-1) * lam p (k+1) ∈ J p k k := by
  have h1 := pred_mul_add (p := p) (lam p (k+1))
  have h2 := p_mul_lam_lt (p := p) k
  have h3 := lam_lt_succ (p := p) (k+1)
  rw [J, mem_Ico]; omega

lemma le_J {k i j : ℕ} (hi : i ≤ k) (hj : j ∈ J p k i) : (p-1) * lam p (k+1) ≤ j := by
  have h1 := pred_mul_add (p := p) (lam p (k+1))
  have h2 := lam_mono (p := p) (show i+1 ≤ k+1 by omega)
  rw [J, mem_Ico] at hj; omega

lemma pred_lam_pos (k : ℕ) : 0 < (p-1) * lam p (k+1) :=
  Nat.mul_pos (by have := hp.out.two_le; omega) (lt_of_le_of_lt (Nat.zero_le _) (lt_lam_succ k))

/-- L'inégalité centrale du lemme 5 : `μ_{k+1,t} + λ_{i+1} ≤ p λ_{k+1} + (i+1-t)p^i(p-1)`,
stricte sauf si `t = 1` et `i = k`. -/
lemma lemma5_ineq {k i t : ℕ} (hi : i ≤ k) (ht1 : 1 ≤ t) (ht : t ≤ k+2) :
    let E : ℤ := (p:ℤ) * lam p (k+1) + ((i:ℤ)+1-t) * ((p:ℤ)^i * ((p:ℤ)-1))
      - ((mu p (k+1) t : ℤ) + lam p (i+1))
    0 ≤ E ∧ (t ≠ 1 ∨ i ≠ k → 0 < E) := by
  intro E
  have hp2 : (2:ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  set q : ℤ := (p:ℤ) - 1 with hq
  set A : ℤ := (p:ℤ)^i with hA
  set B : ℤ := (p:ℤ)^(k+1) with hB
  have hA0 : 0 < A := pow_pos (by omega) _
  have hE : E = B * (((t:ℤ)-1) * q + 1) - A * ((t:ℤ) * q + 1) := by
    simp only [E]
    rw [mu_cast one_le_p ht, lam_succ_cast one_le_p, lam_succ_cast one_le_p, ← hA, ← hq]
    have : (p:ℤ) = q + 1 := by omega
    rw [hB, pow_succ, this]
    push_cast; ring
  have hBA : B - (p:ℤ) * A = (p:ℤ) * A * ((p:ℤ)^(k-i) - 1) := by
    have : B = (p:ℤ) * A * (p:ℤ)^(k-i) := by
      rw [hB, hA, ← pow_succ', ← pow_add]; congr 1; omega
    rw [this]; ring
  have ht' : (0:ℤ) ≤ (t:ℤ) - 1 := by
    have : (1:ℤ) ≤ t := by exact_mod_cast ht1
    omega
  have hc : 0 < ((t:ℤ)-1) * q + 1 := by
    have : 0 ≤ ((t:ℤ)-1) * q := mul_nonneg ht' (by omega)
    omega
  have hsplit : E = (B - (p:ℤ) * A) * (((t:ℤ)-1) * q + 1) + A * (((t:ℤ)-1) * q^2) := by
    have : (p:ℤ) = q + 1 := by omega
    rw [hE, this]; ring
  have h1 : 0 ≤ B - (p:ℤ) * A := by
    rw [hBA]
    have : (1:ℤ) ≤ (p:ℤ)^(k-i) := one_le_pow₀ (by omega)
    exact mul_nonneg (mul_nonneg (by omega) hA0.le) (by omega)
  have h2 : 0 ≤ A * (((t:ℤ)-1) * q^2) := mul_nonneg hA0.le (mul_nonneg ht' (sq_nonneg _))
  refine ⟨hsplit ▸ add_nonneg (mul_nonneg h1 hc.le) h2, fun h => ?_⟩
  rw [hsplit]
  rcases h with h | h
  · have : (0:ℤ) < (t:ℤ) - 1 := by
      have : (1:ℤ) < t := by exact_mod_cast (show 1 < t by omega)
      omega
    have : 0 < A * (((t:ℤ)-1) * q^2) :=
      mul_pos hA0 (mul_pos this (pow_pos (by omega) 2))
    exact add_pos_of_nonneg_of_pos (mul_nonneg h1 hc.le) this
  · have : 0 < B - (p:ℤ) * A := by
      rw [hBA]
      have : (1:ℤ) < (p:ℤ)^(k-i) := one_lt_pow₀ (by omega) (by omega)
      exact mul_pos (mul_pos (by omega) hA0) (by omega)
    exact add_pos_of_pos_of_nonneg (mul_pos this hc) h2

variable {k : ℕ} {A : ℕ → ℕ → ℤ} {d : ℕ → ℕ → ℤ}

/-- **Lemme 5** : toute suite `build` vérifie la condition (ii) au rang `k+1`. -/
theorem lemma5 (hA : ∀ i ≤ k, Good p i (A i)) (hd : Dok p k d) :
    Cond2 p (k+1) (build p k A d) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hq : (0:ℤ) < (p:ℤ) - 1 := by omega
  -- contribution d'un terme décalé
  have term : ∀ i ≤ k, ∀ j ∈ J p k i, ∀ t, 1 ≤ t → t ≤ k+2 → ∀ s, j ≤ s →
      (s:ℤ) - j < ((i:ℤ)+1-t) * ((p:ℤ)^i * ((p:ℤ)-1)) →
      t ≤ i ∧ s - j < mu p i t := by
    intro i _ j _ t _ _ s hjs hlt
    have hti : t ≤ i := by
      by_contra hc
      have : ((i:ℤ)+1-t) ≤ 0 := by
        have : (i:ℤ)+1 ≤ t := by exact_mod_cast (show i+1 ≤ t by omega)
        omega
      have : ((i:ℤ)+1-t) * ((p:ℤ)^i * ((p:ℤ)-1)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg this (mul_nonneg (pow_nonneg (by omega) _) hq.le)
      omega
    refine ⟨hti, ?_⟩
    have : ((s - j : ℕ) : ℤ) < (mu p i t : ℤ) := by
      rw [Nat.cast_sub hjs, mu_cast one_le_p (by omega)]; exact hlt
    exact_mod_cast this
  have jlow : ∀ i ≤ k, ∀ j ∈ J p k i, (p:ℤ) * lam p (k+1) - lam p (i+1) ≤ j := by
    intro i _ j hj
    rw [J, mem_Ico] at hj
    have : ((p * lam p (k+1) : ℕ) : ℤ) ≤ (j:ℤ) + lam p (i+1) := by
      exact_mod_cast (show p * lam p (k+1) ≤ j + lam p (i+1) by omega)
    push_cast at this; omega
  constructor
  · intro t ht s hs
    rcases Nat.eq_zero_or_pos t with rfl | ht1
    · simp
    refine dvd_add ?_ (dvd_sum fun i hi => dvd_sum fun j hj => ?_)
    · -- le terme `g`
      by_cases hps : p ∣ s
      swap
      · simp [gseq_of_not_dvd _ hps]
      obtain ⟨r, rfl⟩ := hps
      rw [gseq_mul]
      have hmu : mu p (k+1) t = p * mu p k (t-1) := by
        have : ((mu p (k+1) t : ℕ) : ℤ) = ((p * mu p k (t-1) : ℕ) : ℤ) := by
          rw [Nat.cast_mul, mu_cast one_le_p (by omega), mu_cast one_le_p (by omega),
            Nat.cast_sub ht1, pow_succ]
          push_cast; ring
        exact_mod_cast this
      rw [hmu] at hs
      have hr := Nat.lt_of_mul_lt_mul_left hs
      have := (hA k le_rfl).cond2.1 (t-1) (by omega) r hr
      have e : (p:ℤ)^t = p * (p:ℤ)^(t-1) := by rw [← pow_succ']; congr 1; omega
      rw [e]; exact mul_dvd_mul_left _ this
    · have hik : i ≤ k := by rw [mem_range] at hi; omega
      refine Dvd.dvd.mul_left ?_ _
      unfold shift
      split_ifs with hjs
      swap
      · exact dvd_zero _
      have ineq := (lemma5_ineq (p := p) hik ht1 (by omega : t ≤ k+2)).1
      have hs' : (s:ℤ) < mu p (k+1) t := by exact_mod_cast hs
      have := jlow i hik j hj
      obtain ⟨hti, hlt⟩ := term i hik j hj t ht1 (by omega) s hjs (by omega)
      exact (hA i hik).cond2.1 t hti _ hlt
  · -- non-divisibilité en `μ_{k+1,1}`
    set s0 := mu p (k+1) 1 with hs0
    set j0 := (p-1) * lam p (k+1) with hj0
    have hj0c : (j0:ℤ) = (p:ℤ) * lam p (k+1) - lam p (k+1) := by
      have := pred_mul_add (p := p) (lam p (k+1))
      have : ((j0:ℕ):ℤ) + lam p (k+1) = (p:ℤ) * lam p (k+1) := by
        rw [hj0]; exact_mod_cast this
      omega
    have hs0e : (s0:ℤ) = j0 + mu p k 1 := by
      rw [hj0c, hs0, mu_cast one_le_p (by omega), mu_cast one_le_p (by omega),
        lam_succ_cast one_le_p, pow_succ]
      push_cast; ring
    have hs0n : s0 = j0 + mu p k 1 := by exact_mod_cast hs0e
    have hg : (p:ℤ) ∣ gseq p (A k) s0 := by
      unfold gseq; split_ifs
      · exact dvd_mul_right _ _
      · exact dvd_zero _
    have other : ∀ i ≤ k, ∀ j ∈ J p k i, (i ≠ k ∨ j ≠ j0) →
        (p:ℤ) ∣ d i j * shift j (A i) s0 := by
      intro i hik j hj hne
      refine Dvd.dvd.mul_left ?_ _
      unfold shift
      split_ifs with hjs
      swap
      · exact dvd_zero _
      have ineq := lemma5_ineq (p := p) (t := 1) hik le_rfl (by omega : 1 ≤ k+2)
      have jl := jlow i hik j hj
      have : (s0:ℤ) - j < ((i:ℤ)+1-(1:ℕ)) * ((p:ℤ)^i * ((p:ℤ)-1)) := by
        rw [← hs0] at ineq
        by_cases hik' : i = k
        · have hjj : j0 < j := by
            have := le_J hik hj
            rcases hne with h | h
            · exact absurd hik' h
            · omega
          have h1 := ineq.1
          have : (j0:ℤ) < j := by exact_mod_cast hjj
          subst hik'
          omega
        · have h1 := ineq.2 (Or.inr hik')
          omega
      obtain ⟨hti, hlt⟩ := term i hik j hj 1 le_rfl (by omega) s0 hjs this
      simpa using (hA i hik).cond2.1 1 hti _ hlt
    intro hc
    have hsum : (p:ℤ) ∣ ∑ i ∈ range (k+1), ∑ j ∈ J p k i, d i j * shift j (A i) s0 := by
      have := dvd_sub hc hg
      rwa [build, add_sub_cancel_left] at this
    rw [sum_range_succ, ← add_sum_erase _ _ (special_mem_J k), ← hj0] at hsum
    have hrest1 : (p:ℤ) ∣ ∑ i ∈ range k, ∑ j ∈ J p k i, d i j * shift j (A i) s0 :=
      dvd_sum fun i hi => dvd_sum fun j hj => by
        rw [mem_range] at hi
        exact other i hi.le j hj (Or.inl hi.ne)
    have hrest2 : (p:ℤ) ∣ ∑ j ∈ (J p k k).erase j0, d k j * shift j (A k) s0 :=
      dvd_sum fun j hj => by
        rw [mem_erase] at hj
        exact other k le_rfl j hj.2 (Or.inr hj.1)
    have := dvd_sub (dvd_sub hsum hrest1) hrest2
    rw [add_sub_cancel_left, add_sub_cancel_right] at this
    rw [hj0, hd.special, ← hj0, shift, if_pos (by omega), neg_one_mul, dvd_neg,
      show s0 - j0 = mu p k 1 by omega] at this
    exact (hA k le_rfl).cond2.2 this

lemma build_lead (hA : ∀ i ≤ k, Good p i (A i)) : build p k A d 0 = (p:ℤ)^(k+1) := by
  rw [build, sum_eq_zero, add_zero]
  · have := gseq_mul (p := p) (A k) 0
    rw [mul_zero] at this
    rw [this, (hA k le_rfl).lead, pow_succ']
  · intro i hi
    refine sum_eq_zero fun j hj => ?_
    have := le_J (by rw [mem_range] at hi; omega : i ≤ k) hj
    have := pred_lam_pos (p := p) k
    rw [shift, if_neg (by omega), mul_zero]

lemma build_supp (hA : ∀ i ≤ k, Good p i (A i)) (s : ℕ) (hs : lam p (k+2) ≤ s) :
    build p k A d s = 0 := by
  rw [build, sum_eq_zero, add_zero]
  · by_cases hps : p ∣ s
    swap
    · exact gseq_of_not_dvd _ hps
    obtain ⟨r, rfl⟩ := hps
    rw [gseq_mul, (hA k le_rfl).supp r, mul_zero]
    have := p_mul_lam_lt (p := p) k
    exact (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le this hs)).le
  · intro i hi
    refine sum_eq_zero fun j hj => ?_
    have hik : i ≤ k := by rw [mem_range] at hi; omega
    rw [J, mem_Ico] at hj
    unfold shift; split_ifs
    · rw [(hA i hik).supp (s - j) (by omega), mul_zero]
    · rw [mul_zero]

lemma build_sparse (hA : ∀ i ≤ k, Good p i (A i)) (hd : Dok p k d) (s : ℕ) (hs : ¬ p ∣ s) :
    build p k A d s = 0 := by
  rw [build, gseq_of_not_dvd _ hs, zero_add]
  refine sum_eq_zero fun i hi => sum_eq_zero fun j _ => ?_
  have hik : i ≤ k := by rw [mem_range] at hi; omega
  by_cases h0 : d i j = 0
  · rw [h0, zero_mul]
  have hj := hd.dvd i hik j h0
  unfold shift; split_ifs with hjs
  · rw [(hA i hik).sparse (s - j), mul_zero]
    intro hc
    have := Nat.dvd_add hc hj
    rw [Nat.sub_add_cancel hjs] at this
    exact hs this
  · rw [mul_zero]

/-- Annulation successive des dénominateurs à l'aide des `y i` d'ordre exact `-(i+1)`. -/
lemma cancel (y : ℕ → ℚ) (m : ℕ) (hy : ∀ i < m, IsPUnit p ((p:ℚ)^(i+1) * y i))
    (x : ℚ) (hx : (p:ℚ)^m * x ∈ Zp p) :
    ∃ e : ℕ → ℤ, x + ∑ i ∈ range m, (e i : ℚ) * y i ∈ Zp p := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  induction m generalizing x with
  | zero => exact ⟨0, by simpa using hx⟩
  | succ m ih =>
    set w := (p:ℚ)^(m+1) * x with hw
    set u := (p:ℚ)^(m+1) * y m with hu
    have hum := hy m (Nat.lt_succ_self m)
    rw [← hu] at hum
    -- on cherche `c` tel que `(w + c u)/p ∈ Z_p`
    have hden : ∀ q : ℚ, q ∈ Zp p → ((q.den : ℤ) : ZMod p) ≠ 0 := by
      intro q hq h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
      exact hq (Int.natCast_dvd_natCast.1 h)
    have hqd : ∀ q : ℚ, q * (q.den : ℚ) = q.num := fun q => Rat.mul_den_eq_num q
    have hunum : ((u.num : ℤ) : ZMod p) ≠ 0 := by
      intro h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← int_div_p_mem_iff] at h
      apply hum.2
      have hd0 : (u.den:ℚ) ≠ 0 := by exact_mod_cast u.den_nz
      have : u / p = (u.num : ℚ) / p * (u.den : ℚ)⁻¹ := by
        rw [← hqd u]; field_simp
      rw [this]
      exact mul_mem h (inv_natCast_mem hum.1)
    obtain ⟨c, hc⟩ : ∃ c : ℤ, (p:ℤ) ∣ w.num * u.den + c * (u.num * w.den) := by
      refine ⟨((-((w.num : ZMod p) * ((u.den:ℤ) : ZMod p))
        / ((u.num : ZMod p) * ((w.den:ℤ) : ZMod p))).val : ℤ), ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_add, Int.cast_mul]
      rw [Int.cast_natCast (R := ZMod p) (ZMod.val _), ZMod.natCast_zmod_val,
        div_mul_cancel₀ _ (mul_ne_zero hunum (hden w hx)), add_neg_cancel]
    have hwu : (w + c * u) / p ∈ Zp p := by
      have hwd : (w.den:ℚ) ≠ 0 := by exact_mod_cast w.den_nz
      have hud : (u.den:ℚ) ≠ 0 := by exact_mod_cast u.den_nz
      have : (w + c * u) / p = ((w.num * u.den + c * (u.num * w.den) : ℤ) : ℚ) / p
          * (w.den : ℚ)⁻¹ * (u.den : ℚ)⁻¹ := by
        push_cast
        rw [← hqd w, ← hqd u]; field_simp
      rw [this]
      exact mul_mem (mul_mem ((int_div_p_mem_iff _).2 hc) (inv_natCast_mem hx))
        (inv_natCast_mem hum.1)
    have hx' : (p:ℚ)^m * (x + c * y m) ∈ Zp p := by
      have : (p:ℚ)^m * (x + c * y m) = (w + c * u) / p := by
        rw [hw, hu, pow_succ]; field_simp
      rwa [this]
    obtain ⟨e, he⟩ := ih (fun i hi => hy i (by omega)) _ hx'
    refine ⟨Function.update e m c, ?_⟩
    rw [sum_range_succ, Function.update_self]
    have : ∑ i ∈ range m, ((Function.update e m c i : ℤ) : ℚ) * y i
        = ∑ i ∈ range m, (e i : ℚ) * y i :=
      sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (by rw [mem_range] at hi; omega)]
    rw [this]
    rw [add_comm (∑ i ∈ range m, (e i : ℚ) * y i), ← add_assoc]
    rwa [add_right_comm] at he ⊢

lemma Bsum_build (t : ℕ) :
    Bsum (fun s => (build p k A d s : ℚ)) t
      = Bsum (fun s => (gseq p (A k) s : ℚ)) t
        + ∑ i ∈ range (k+1), ∑ j ∈ J p k i,
            (d i j : ℚ) * Bsum (fun s => (A i s : ℚ)) (t - j) := by
  have : (fun s => (build p k A d s : ℚ)) = fun s => (gseq p (A k) s : ℚ)
      + ∑ i ∈ range (k+1), ∑ j ∈ J p k i, (d i j : ℚ) * shift j (fun s => (A i s : ℚ)) s := by
    funext s
    simp only [build, shift]
    push_cast
    rfl
  rw [this, Bsum_add, Bsum_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Bsum_sum]
  exact sum_congr rfl fun j _ => by rw [Bsum_const_mul, Bsum_shift]

/-- L'itération sur `n₀` : on obtient l'intégralité jusqu'à l'indice `N`. -/
lemma iterate (hA : ∀ i ≤ k, Good p i (A i)) (N : ℕ) (hN : p * lam p (k+1) + 1 ≤ N)
    (hN' : N ≤ lam p (k+2)) :
    ∃ d, Dok p k d ∧
      (∀ i ≤ k, ∀ j, d i j ≠ 0 → j + lam p (i+1) < N ∨ (i = k ∧ j = (p-1) * lam p (k+1))) ∧
      ∀ t < N, Bsum (fun s => (build p k A d s : ℚ)) t ∈ Zp p := by
  have hp2 : 2 ≤ p := hp.out.two_le
  set j0 := (p-1) * lam p (k+1) with hj0
  have hj0a : j0 + lam p (k+1) = p * lam p (k+1) := pred_mul_add _
  clear_value j0
  induction N, hN using Nat.le_induction with
  | base =>
    let d : ℕ → ℕ → ℤ := fun i j => if i = k ∧ j = j0 then -1 else 0
    have hd : Dok p k d :=
      ⟨if_pos ⟨rfl, hj0.symm⟩, fun i _ j h => by
        simp only [d, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
        rw [h.1.2, hj0]
        exact Dvd.dvd.mul_left (p_dvd_lam k) _⟩
    refine ⟨d, hd, fun i _ j h => Or.inr ?_, fun t ht => ?_⟩
    · simp only [d, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
      exact h.1
    have hB : Bsum (fun s => (build p k A d s : ℚ)) t
        = Bsum (fun s => (gseq p (A k) s : ℚ)) t - Bsum (fun s => (A k s : ℚ)) (t - j0) := by
      rw [Bsum_build, sum_eq_single k, sum_eq_single j0]
      · simp only [d, and_self, if_true]
        push_cast; ring
      · intro j _ hj
        simp [d, hj]
      · intro h; rw [hj0] at h; exact absurd (special_mem_J k) h
      · intro i _ hi
        simp [d, hi]
      · intro h; exact absurd (self_mem_range_succ k) h
    rw [hB]
    rcases Nat.lt_or_ge t (p * lam p (k+1)) with h | h
    · have := lt_lam_succ (p := p) k
      exact sub_mem (Bsum_gseq_mem (hA k le_rfl) h) ((hA k le_rfl).integ _ (by omega))
    · obtain rfl : t = p * lam p (k+1) := by omega
      rw [Bsum_gseq_top (hA k le_rfl), show p * lam p (k+1) - j0 = lam p (k+1) by omega, sub_self]
      exact zero_mem _
  | succ N hN ih =>
    obtain ⟨d, hd, hdlt, hint⟩ := ih (by omega)
    have hNl : N < lam p (k+2) := by omega
    set x := Bsum (fun s => (build p k A d s : ℚ)) N with hx
    by_cases hxm : x ∈ Zp p
    · refine ⟨d, hd, fun i hi j h => (hdlt i hi j h).imp_left (by omega), fun t ht => ?_⟩
      rcases Nat.lt_or_ge t N with h | h
      · exact hint t h
      · obtain rfl : t = N := by omega
        exact hxm
    have hbound : (p:ℚ)^(k+1) * x ∈ Zp p := Bsum_mem_of_cond2 (lemma5 hA hd) hNl
    have hpN : p ∣ N := by
      by_contra hpN
      apply hxm
      rw [hx, Bsum]
      refine sum_mem fun s hs => mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_
      rw [mem_range] at hs
      by_cases hps : p ∣ s
      swap
      · simp [build_sparse hA hd s hps]
      have : ¬ p ∣ N - s := fun h => hpN (by
        have := Nat.dvd_add h hps
        rwa [Nat.sub_add_cancel hs.le] at this)
      rw [div_eq_mul_inv]
      exact mul_mem (intCast_mem _ _) (inv_natCast_mem this)
    obtain ⟨e, he⟩ := cancel (p := p) (fun i => Bsum (fun s => (A i s : ℚ)) (lam p (i+1))) (k+1)
      (fun i hi => Bsum_lam_unit (hA i (by omega)).cond2) x hbound
    have hlamN : ∀ i ≤ k, lam p (i+1) ≤ p * lam p (k+1) := fun i hi =>
      (lam_mono (by omega)).trans (Nat.le_mul_of_pos_left _ hp.out.pos)
    have hjmem : ∀ i ≤ k, N - lam p (i+1) ∈ J p k i := by
      intro i hi
      have := hlamN i hi
      rw [J, mem_Ico]; omega
    let d' : ℕ → ℕ → ℤ := fun i j => d i j + if j = N - lam p (i+1) then e i else 0
    have hne : ∀ i ≤ k, j0 = N - lam p (i+1) → False := by
      intro i hi h
      have := lam_mono (p := p) (show i+1 ≤ k+1 by omega)
      have := hlamN i hi
      omega
    have hd' : Dok p k d' := by
      constructor
      · simp only [d', ← hj0]
        rw [if_neg (hne k le_rfl), add_zero, hj0]
        exact hd.special
      · intro i hi j h
        by_cases hj : j = N - lam p (i+1)
        · rw [hj]
          obtain ⟨u, hu⟩ := p_dvd_lam (p := p) i
          exact Nat.dvd_sub hpN ⟨u, hu⟩
        · simp only [d', if_neg hj, add_zero] at h
          exact hd.dvd i hi j h
    have hB : ∀ t, Bsum (fun s => (build p k A d' s : ℚ)) t
        = Bsum (fun s => (build p k A d s : ℚ)) t
          + ∑ i ∈ range (k+1), (e i : ℚ)
              * Bsum (fun s => (A i s : ℚ)) (t - (N - lam p (i+1))) := by
      intro t
      rw [Bsum_build, Bsum_build, add_assoc, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := by rw [mem_range] at hi; omega
      simp only [d', Int.cast_add, add_mul, sum_add_distrib]
      congr 1
      rw [sum_eq_single (N - lam p (i+1))]
      · rw [if_pos rfl]
      · intro j _ hj; rw [if_neg hj]; simp
      · exact fun h => absurd (hjmem i hik) h
    refine ⟨d', hd', fun i hi j h => ?_, fun t ht => ?_⟩
    · by_cases hj : j = N - lam p (i+1)
      · left
        have := hlamN i hi
        omega
      · simp only [d', if_neg hj, add_zero] at h
        exact (hdlt i hi j h).imp_left (by omega)
    rw [hB]
    rcases Nat.lt_or_ge t N with h | h
    · refine add_mem (hint t h) (sum_mem fun i hi => mul_mem (intCast_mem _ _) ?_)
      have hik : i ≤ k := by rw [mem_range] at hi; omega
      have := hlamN i hik
      have : 0 < lam p (i+1) := lt_of_le_of_lt (Nat.zero_le _) (lt_lam_succ i)
      exact (hA i hik).integ _ (by omega)
    · obtain rfl : t = N := by omega
      rw [← hx]
      have : ∑ i ∈ range (k+1), (e i : ℚ) * Bsum (fun s => (A i s : ℚ)) (t - (t - lam p (i+1)))
          = ∑ i ∈ range (k+1), (e i : ℚ) * Bsum (fun s => (A i s : ℚ)) (lam p (i+1)) := by
        refine sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := by rw [mem_range] at hi; omega
        have := hlamN i hik
        rw [Nat.sub_sub_self (by omega)]
      rwa [this]

/-- Le pas de récurrence : relations liant `a^(k+1) = b` aux suites précédentes. -/
structure Step (p : ℕ) [Fact p.Prime] (k : ℕ) (A : ℕ → ℕ → ℤ) (b : ℕ → ℤ) : Prop where
  good : Good p (k+1) b
  five : ∀ s, p * s < (p-1) * lam p (k+1) → b (p * s) = p * A k s
  six : ∃ d, d k ((p-1) * lam p (k+1)) = -1 ∧ b = build p k A d

lemma exists_step (hA : ∀ i ≤ k, Good p i (A i)) : ∃ b, Step p k A b := by
  obtain ⟨d, hd, _, hint⟩ := iterate hA (lam p (k+2)) (p_mul_lam_lt k) le_rfl
  refine ⟨build p k A d, ⟨⟨build_lead hA, build_supp hA, lemma5 hA hd, hint,
    build_sparse hA hd⟩, fun s hs => ?_, d, hd.special, rfl⟩⟩
  rw [build, gseq_mul, sum_eq_zero, add_zero]
  intro i hi
  refine sum_eq_zero fun j hj => ?_
  have := le_J (by rw [mem_range] at hi; omega : i ≤ k) hj
  rw [shift, if_neg (by omega), mul_zero]

lemma build_congr {A A' : ℕ → ℕ → ℤ} (h : ∀ i ≤ k, A i = A' i) :
    build p k A d = build p k A' d := by
  funext s
  rw [build, build, h k le_rfl]
  congr 1
  exact sum_congr rfl fun i hi => by rw [h i (by rw [mem_range] at hi; omega)]

lemma Step.congr {A A' : ℕ → ℕ → ℤ} {b} (h : ∀ i ≤ k, A i = A' i) (s : Step p k A b) :
    Step p k A' b := by
  refine ⟨s.good, fun t ht => ?_, ?_⟩
  · rw [← h k le_rfl]; exact s.five t ht
  · obtain ⟨d, h1, h2⟩ := s.six
    exact ⟨d, h1, h2.trans (build_congr h)⟩

lemma good_zero : Good p 0 (fun s => if s = 0 then 1 else 0) := by
  have hmu : mu p 0 1 = 0 := by simp [mu]
  refine ⟨by simp, fun s hs => ?_, ⟨fun t ht s _ => ?_, ?_⟩, fun t ht => ?_, fun s hs => ?_⟩
  · rw [lam_one] at hs
    have := hp.out.pos
    exact if_neg (by omega)
  · obtain rfl : t = 0 := by omega
    simp
  · rw [hmu]
    simp only [↓reduceIte]
    exact_mod_cast hp.out.not_dvd_one
  · rw [Bsum]
    refine sum_mem fun s hs => mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_
    rw [mem_range] at hs
    rw [lam_one] at ht
    rw [div_eq_mul_inv]
    exact mul_mem (intCast_mem _ _)
      (inv_natCast_mem (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  · exact if_neg (by rintro rfl; exact hs (dvd_zero _))

open Classical in
/-- Choix d'une suite `a^(k+1)` vérifiant `Step`, à partir des précédentes. -/
noncomputable def next (p : ℕ) [Fact p.Prime] (k : ℕ) (A : ℕ → ℕ → ℤ) : ℕ → ℤ :=
  if h : ∃ b, Step p k A b then h.choose else 0

lemma next_spec {k : ℕ} {A : ℕ → ℕ → ℤ} (h : ∃ b, Step p k A b) : Step p k A (next p k A) := by
  unfold next
  rw [dif_pos h]
  exact h.choose_spec

/-- La table `(a^(0), …, a^(k))`, construite par récurrence sur `k`. -/
noncomputable def tab (p : ℕ) [Fact p.Prime] : ℕ → ℕ → ℕ → ℤ
  | 0 => fun _ s => if s = 0 then 1 else 0
  | k+1 => Function.update (tab p k) (k+1) (next p k (tab p k))

/-- Les suites `a^(k)`. -/
noncomputable def aseq (p : ℕ) [Fact p.Prime] (k : ℕ) : ℕ → ℤ := tab p k k

lemma tab_eq {i k : ℕ} (h : i ≤ k) : tab p k i = aseq p i := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ k ih =>
    rcases Nat.lt_or_ge i (k+1) with h' | h'
    · rw [tab, Function.update_of_ne (by omega), ih (by omega)]
    · obtain rfl : i = k+1 := by omega
      rfl

lemma aseq_succ (k : ℕ) : aseq p (k+1) = next p k (tab p k) := by
  rw [aseq, tab, Function.update_self]

lemma aseq_good_step (k : ℕ) :
    (∀ i ≤ k, Good p i (aseq p i)) ∧ Step p k (aseq p) (aseq p (k+1)) := by
  have step : ∀ k, (∀ i ≤ k, Good p i (aseq p i)) → Step p k (aseq p) (aseq p (k+1)) := by
    intro k hg
    have heq : ∀ i ≤ k, aseq p i = tab p k i := fun i hi => (tab_eq hi).symm
    have hex : ∃ b, Step p k (tab p k) b := by
      obtain ⟨b, hb⟩ := exists_step hg
      exact ⟨b, hb.congr heq⟩
    rw [aseq_succ]
    exact (next_spec hex).congr fun i hi => (heq i hi).symm
  have good : ∀ k, ∀ i ≤ k, Good p i (aseq p i) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      exact good_zero
    | succ k ih =>
      intro i hi
      rcases Nat.lt_or_ge i (k+1) with h | h
      · exact ih i (by omega)
      · obtain rfl : i = k+1 := by omega
        exact (step k ih).good
  exact ⟨good k, step k (good k)⟩

lemma aseq_good (k : ℕ) : Good p k (aseq p k) := (aseq_good_step k).1 k le_rfl

lemma aseq_step (k : ℕ) : Step p k (aseq p) (aseq p (k+1)) := (aseq_good_step k).2

end BrizolisStraus
