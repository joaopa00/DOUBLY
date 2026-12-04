/-
  Partie 3 : lemmes 3 et 4, théorème 1, lemme 1.
-/
import DoublyIntegerValued.Theorem1
import Mathlib.Algebra.Polynomial.Sequence

open Polynomial Finset

namespace BrizolisStraus

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Compléments sur le développement `comb` -/

lemma comb_inj {a b : ℕ → ℚ} {n : ℕ} (h : comb a n = comb b n) : ∀ s ≤ n, a s = b s := by
  induction n with
  | zero =>
    intro s hs
    obtain rfl : s = 0 := by omega
    simpa [comb_zero] using h
  | succ n ih =>
    intro s hs
    rcases Nat.lt_or_ge s (n+1) with h' | h'
    · refine ih ?_ s (by omega)
      rw [← Δ_comb_succ a, ← Δ_comb_succ b, h]
    · obtain rfl : s = n+1 := by omega
      rw [← comb_eval_zero a, ← comb_eval_zero b, h]

lemma comb_congr {a b : ℕ → ℚ} {n : ℕ} (h : ∀ s ≤ n, a s = b s) : comb a n = comb b n :=
  sum_congr rfl fun s hs => by rw [h s (by rw [mem_range] at hs; omega)]

lemma comb_sub (a b : ℕ → ℚ) (n : ℕ) : comb (fun s => a s - b s) n = comb a n - comb b n := by
  simp only [comb, ← sum_sub_distrib, map_sub, sub_mul]

lemma comb_add (a b : ℕ → ℚ) (n : ℕ) : comb (fun s => a s + b s) n = comb a n + comb b n := by
  simp only [comb, ← sum_add_distrib, map_add, add_mul]

lemma comb_const_mul (c : ℚ) (a : ℕ → ℚ) (n : ℕ) : comb (fun s => c * a s) n = C c * comb a n := by
  simp only [comb, mul_sum, map_mul, mul_assoc]

lemma comb_sum {ι : Type*} (I : Finset ι) (a : ι → ℕ → ℚ) (n : ℕ) :
    comb (fun s => ∑ i ∈ I, a i s) n = ∑ i ∈ I, comb (a i) n := by
  simp only [comb, map_sum, sum_mul]
  exact sum_comm

lemma comb_drop {b : ℕ → ℚ} (h : b 0 = 0) (n : ℕ) :
    comb b (n+1) = comb (fun s => b (s+1)) n := by
  rw [comb, sum_range_succ', h, map_zero, zero_mul, add_zero, comb]
  exact sum_congr rfl fun s _ => by rw [Nat.add_sub_add_right]

lemma comb_shift (a : ℕ → ℚ) {j n : ℕ} (h : j ≤ n) : comb (shift j a) n = comb a (n - j) := by
  induction j generalizing n with
  | zero => exact comb_congr fun s _ => by simp [shift]
  | succ j ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    rw [comb_drop (by simp [shift]), Nat.add_sub_add_right, ← ih (by omega)]
    exact comb_congr fun s _ => by
      simp only [shift, Nat.add_sub_add_right, Nat.add_le_add_iff_right]

lemma comb_shift_of_lt (a : ℕ → ℚ) {j n : ℕ} (h : n < j) : comb (shift j a) n = 0 :=
  sum_eq_zero fun s hs => by
    rw [mem_range] at hs
    rw [shift, if_neg (by omega), map_zero, zero_mul]

lemma comb_natDegree_le (a : ℕ → ℚ) (n : ℕ) : (comb a n).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (natDegree_C_mul_le _ _).trans (by rw [binom_natDegree]; omega)

lemma comb_coeff_top (a : ℕ → ℚ) (n : ℕ) : (comb a n).coeff n = a 0 * (n.factorial : ℚ)⁻¹ := by
  rw [comb, finsetSum_coeff, sum_eq_single 0]
  · rw [coeff_C_mul, Nat.sub_zero, binom_coeff_self]
  · intro s hs h0
    rw [mem_range] at hs
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [binom_natDegree]; omega), mul_zero]
  · simp

lemma comb_degree {a : ℕ → ℚ} (h : a 0 ≠ 0) (n : ℕ) : (comb a n).degree = n := by
  have hc : (comb a n).coeff n ≠ 0 := by
    rw [comb_coeff_top]
    exact mul_ne_zero h (inv_ne_zero (by exact_mod_cast n.factorial_ne_zero))
  exact le_antisymm (degree_le_of_natDegree_le (comb_natDegree_le a n)) (le_degree_of_ne_zero hc)

lemma comb_linearIndependent {e : ℕ → ℕ → ℚ} (h : ∀ n, e n 0 ≠ 0) :
    LinearIndependent ℚ (fun n => comb (e n) n) :=
  Polynomial.Sequence.linearIndependent ⟨fun n => comb (e n) n, fun n => comb_degree (h n) n⟩

/-- Tout polynôme de degré `≤ n` s'écrit `comb a n`. -/
lemma exists_comb (n : ℕ) (f : ℚ[X]) (h : f.natDegree ≤ n) : ∃ a, f = comb a n := by
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ => f.coeff 0, ?_⟩
    rw [comb_zero]; exact eq_C_of_natDegree_le_zero h
  | succ n ih =>
    have hΔ : (Δ f).natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      have e : Δ f = taylor 1 f - f := by rw [Δ, taylor_apply, map_one]
      rw [e, coeff_sub, sub_eq_zero]
      rcases Nat.lt_or_ge f.natDegree m with h' | h'
      · rw [coeff_eq_zero_of_natDegree_lt h',
          coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]
      · obtain rfl : m = f.natDegree := by omega
        exact coeff_taylor_natDegree 1 f
    obtain ⟨a, ha⟩ := ih _ hΔ
    refine ⟨Function.update a (n+1) (f.eval 0), eq_of_Δ ?_ ?_⟩
    · rw [ha, Δ_comb_succ]
      exact comb_congr fun s hs => by rw [Function.update_of_ne (by omega)]
    · rw [comb_eval_zero, Function.update_self]

lemma Adm.mono {a : ℕ → ℚ} {m n : ℕ} (h : Adm p a n) (hm : m ≤ n) : Adm p a m :=
  ⟨fun s hs => h.1 s (hs.trans hm), fun t ht => h.2 t (ht.trans hm)⟩

/-- La suite rationnelle associée à la suite entière `a^(k)`. -/
noncomputable def α (p : ℕ) [Fact p.Prime] (k : ℕ) : ℕ → ℚ := fun s => (aseq p k s : ℚ)

lemma α_zero (k : ℕ) : α p k 0 = (p:ℚ)^k := by
  rw [α, (aseq_good k).lead]; push_cast; rfl

lemma adm_α {k n : ℕ} (h : n < lam p (k+1)) : Adm p (α p k) n :=
  ⟨fun _ _ => intCast_mem _ _, fun t ht => (aseq_good k).integ t (by omega)⟩

lemma adm_α_kidx (n : ℕ) : Adm p (α p (kidx p n)) n := adm_α (lt_lam_kidx_succ n)

/-! ## Génération par des polynômes ayant le bon coefficient dominant -/

lemma span_aux (e : ℕ → ℕ → ℚ) (n : ℕ)
    (he : ∀ m ≤ n, Adm p (e m) m ∧ e m 0 = (p:ℚ)^(kidx p m))
    (hl : ∀ m ≤ n, ∀ a, Adm p a m → a 0 / (p:ℚ)^(kidx p m) ∈ Zp p)
    (a : ℕ → ℚ) (ha : Adm p a n) :
    ∃ c : ℕ → ℚ, (∀ j, c j ∈ Zp p) ∧
      comb a n = ∑ j ∈ range (n+1), C (c j) * comb (e (n-j)) (n-j) := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  induction n generalizing a with
  | zero =>
    set c := a 0 / (p:ℚ)^(kidx p 0) with hc
    refine ⟨fun _ => c, fun _ => hl 0 le_rfl a ha, ?_⟩
    rw [sum_range_one, comb_zero, Nat.sub_zero, comb_zero, (he 0 le_rfl).2, ← C_mul, hc,
      div_mul_cancel₀ _ (pow_ne_zero _ hp0)]
  | succ n ih =>
    set c0 := a 0 / (p:ℚ)^(kidx p (n+1)) with hc0
    have hc0m : c0 ∈ Zp p := hl _ le_rfl a ha
    set b : ℕ → ℚ := fun s => a s - c0 * e (n+1) s with hb
    have hb0 : b 0 = 0 := by
      simp only [hb, (he _ le_rfl).2, hc0]
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hp0), sub_self]
    have hbc : comb b (n+1) = comb a (n+1) - C c0 * comb (e (n+1)) (n+1) := by
      rw [hb, comb_sub, comb_const_mul]
    have hbm : comb (fun s => b (s+1)) n ∈ Rpk p 1 := by
      rw [← comb_drop hb0, hbc]
      refine sub_mem ((comb_mem_R1p_iff _ _).2 ha) ?_
      have h1 := (comb_mem_R1p_iff _ _).2 (he _ le_rfl).1
      exact (R1p p).smul_mem (⟨c0, hc0m⟩ : Zp p) h1 |> fun h => by
        change (c0 : ℚ) • comb (e (n+1)) (n+1) ∈ Rpk p 1 at h
        rwa [smul_eq_C_mul] at h
    obtain ⟨c, hc, heq⟩ := ih (fun m hm => he m (by omega)) (fun m hm => hl m (by omega)) _
      ((comb_mem_R1p_iff _ _).1 hbm)
    refine ⟨fun j => Nat.casesOn j c0 c, fun j => ?_, ?_⟩
    · cases j with
      | zero => exact hc0m
      | succ j => exact hc j
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [← heq, ← comb_drop hb0, hbc]
    exact (sub_add_cancel _ _).symm

lemma inv_mem_of_punit {w : ℚ} (h : IsPUnit p w) : w ≠ 0 ∧ w⁻¹ ∈ Zp p := by
  have h0 : w ≠ 0 := by
    rintro rfl
    exact h.2 (by simp)
  refine ⟨h0, ?_⟩
  have hn : ¬ p ∣ w.num.natAbs := by
    intro hc
    apply h.2
    have h1 := (int_div_p_mem_iff (p := p) w.num).2 (Int.natCast_dvd.2 hc)
    have : w / p = (w.num:ℚ)/p * (w.den:ℚ)⁻¹ := by
      conv_lhs => rw [← Rat.num_div_den w]
      ring
    rw [this]
    exact mul_mem h1 (inv_natCast_mem h.1)
  have hnum : w.num ≠ 0 := Rat.num_ne_zero.2 h0
  rw [mem_Zp, Rat.den_inv_of_ne_zero h0]
  exact hn

/-- Le fait clé (lemme 3) : pour `f ∈ R_p^1` de degré `n`, `p^{k(p,n)}` divise `a₀`. -/
theorem leading_dvd (n : ℕ) (a : ℕ → ℚ) (ha : Adm p a n) : a 0 / (p:ℚ)^(kidx p n) ∈ Zp p := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    obtain hK | ⟨k, hK⟩ : kidx p n = 0 ∨ ∃ k, kidx p n = k+1 := by
      cases h : kidx p n with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr ⟨k, rfl⟩
    · rw [hK, pow_zero, div_one]
      exact ha.1 0 (Nat.zero_le _)
    rw [hK]
    set N := lam p (k+1) with hN
    have hNn : N ≤ n := by rw [hN, ← hK]; exact lam_kidx_le n
    have hkN : kidx p N = k+1 := kidx_eq le_rfl (lam_lt_succ _)
    rcases Nat.lt_or_ge N n with hlt | hge
    · rw [← hkN]
      exact ih N hlt a (ha.mono hNn)
    replace ha : Adm p a N := ha.mono hNn
    obtain ⟨M, hM⟩ : ∃ M, N = M+1 :=
      ⟨N-1, by have := lt_lam_succ (p := p) k; omega⟩
    have hkM : kidx p M = k := by
      refine kidx_eq ?_ (by omega)
      have := lam_lt_succ (p := p) k
      omega
    -- développement de `comb a (N-1)` sur la base de degrés inférieurs (équations (1), (2))
    obtain ⟨c, hc, heq⟩ := span_aux (p := p) (fun m => α p (kidx p m)) M
      (fun m _ => ⟨adm_α_kidx m, α_zero _⟩)
      (fun m hm b hb => ih m (by omega) b hb) a (ha.mono (by omega))
    have hseq : ∀ s ≤ M, a s
        = ∑ j ∈ range (M+1), c j * shift j (α p (kidx p (M-j))) s := by
      refine comb_inj ?_
      rw [heq, comb_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [comb_const_mul, comb_shift _ (by omega)]
    have ha0 : a 0 = c 0 * (p:ℚ)^k := by
      rw [hseq 0 (Nat.zero_le _), sum_eq_single 0]
      · simp [shift, hkM, α_zero]
      · intro j _ hj
        rw [shift, if_neg (by omega), mul_zero]
      · simp
    set b : ℕ → ℚ := fun s => a s - c 0 * α p k s with hb
    have hbN : (p:ℚ)^k * Bsum b N ∈ Zp p := by
      have : Bsum b N = ∑ j ∈ range M, c (j+1) * Bsum (α p (kidx p (M-(j+1)))) (N - (j+1)) := by
        have : Bsum b N
            = Bsum (fun s => ∑ j ∈ range M, c (j+1) * shift (j+1) (α p (kidx p (M-(j+1)))) s) N := by
          refine Bsum_congr fun s hs => ?_
          simp only [hb]
          rw [hseq s (by omega), sum_range_succ']
          simp [shift, hkM]
        rw [this, Bsum_sum]
        exact sum_congr rfl fun j _ => by rw [Bsum_const_mul, Bsum_shift]
      rw [this, mul_sum]
      refine sum_mem fun j hj => ?_
      rw [mem_range] at hj
      rw [mul_left_comm]
      refine mul_mem (hc _) ?_
      set i := kidx p (M-(j+1)) with hi
      have h1 : M-(j+1) < lam p (i+1) := lt_lam_kidx_succ _
      rcases Nat.lt_or_ge (N-(j+1)) (lam p (i+1)) with h2 | h2
      · exact mul_mem (pow_mem (natCast_mem _ _) _) ((aseq_good i).integ _ h2)
      have h3 : N-(j+1) = lam p (i+1) := by omega
      have hik : i < k := by
        have : lam p (i+1) < lam p (k+1) := by omega
        have := (lam_strictMono (p := p)).lt_iff_lt.1 this
        omega
      have hu := (Bsum_lam_unit (aseq_good (p := p) i).cond2).1
      rw [h3]
      have : (p:ℚ)^k = (p:ℚ)^(k-(i+1)) * (p:ℚ)^(i+1) := by
        rw [← pow_add]; congr 1; omega
      rw [this, mul_assoc]
      exact mul_mem (pow_mem (natCast_mem _ _) _) hu
    set y := Bsum (α p k) N with hy
    have hu : IsPUnit p ((p:ℚ)^(k+1) * y) := Bsum_lam_unit (aseq_good (p := p) k).cond2
    have hBb : Bsum b N = Bsum a N - c 0 * y := by
      have : Bsum a N = Bsum (fun s => b s + c 0 * α p k s) N :=
        Bsum_congr fun s _ => by simp [hb]
      rw [this, Bsum_add, Bsum_const_mul, ← hy, add_sub_cancel_right]
    have hcy : c 0 * ((p:ℚ)^(k+1) * y) / p ∈ Zp p := by
      have : c 0 * ((p:ℚ)^(k+1) * y) / p = (p:ℚ)^k * Bsum a N - (p:ℚ)^k * Bsum b N := by
        rw [hBb, pow_succ]; field_simp; ring
      rw [this]
      exact sub_mem (mul_mem (pow_mem (natCast_mem _ _) _) (ha.2 N le_rfl)) hbN
    obtain ⟨hu0, hui⟩ := inv_mem_of_punit hu
    have : a 0 / (p:ℚ)^(k+1) = c 0 * ((p:ℚ)^(k+1) * y) / p * ((p:ℚ)^(k+1) * y)⁻¹ := by
      have hy0 : y ≠ 0 := right_ne_zero_of_mul hu0
      rw [ha0, pow_succ]; field_simp
    rw [this]
    exact mul_mem hcy hui

/-- **Lemme 3** : si `n ≥ λ_{k+1}` et `f = Σ a_s C(x,n-s) ∈ R_p^1`, alors `a₀ ≡ 0 (mod p^{k+1})`. -/
theorem lemma3 (k n : ℕ) (hn : lam p (k+1) ≤ n) (a : ℕ → ℚ) (hf : comb a n ∈ Rpk p 1) :
    a 0 / (p:ℚ)^(k+1) ∈ Zp p := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h := leading_dvd n a ((comb_mem_R1p_iff _ _).1 hf)
  have hk := le_kidx (p := p) hn
  have : a 0 / (p:ℚ)^(k+1) = a 0 / (p:ℚ)^(kidx p n) * (p:ℚ)^(kidx p n - (k+1)) := by
    have : (p:ℚ)^(kidx p n) = (p:ℚ)^(kidx p n - (k+1)) * (p:ℚ)^(k+1) := by
      rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  rw [this]
  exact mul_mem h (pow_mem (natCast_mem _ _) _)

/-! ## Bases de `R_p^1` -/

/-- Toute famille `comb (e n) n` de `R_p^1` de coefficients dominants `p^{k(p,n)}` est une base. -/
theorem exists_basis_Zp (e : ℕ → ℕ → ℚ)
    (he : ∀ n, Adm p (e n) n) (h0 : ∀ n, e n 0 = (p:ℚ)^(kidx p n)) :
    ∃ b : Module.Basis ℕ (Zp p) (R1p p), ∀ n, (b n : ℚ[X]) = comb (e n) n := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  let v : ℕ → R1p p := fun n => ⟨comb (e n) n, (comb_mem_R1p_iff _ _).2 (he n)⟩
  have hli : LinearIndependent (Zp p) v := by
    apply LinearIndependent.of_comp (R1p p).subtype
    have := comb_linearIndependent (e := e) (fun n => by rw [h0]; exact pow_ne_zero _ hp0)
    refine this.restrict_scalars ?_
    intro x y h
    simp only [Subring.smul_def, smul_eq_mul, mul_one] at h
    exact Subtype.ext h
  have hsp : ⊤ ≤ Submodule.span (Zp p) (Set.range v) := by
    rintro ⟨f, hf⟩ -
    obtain ⟨a, ha⟩ := exists_comb f.natDegree f le_rfl
    set n := f.natDegree
    have haa : Adm p a n := (comb_mem_R1p_iff _ _).1 (ha ▸ hf)
    obtain ⟨c, hc, heq⟩ := span_aux (p := p) e n (fun m _ => ⟨he m, h0 m⟩)
      (fun m _ b hb => leading_dvd m b hb) a haa
    have : (⟨f, hf⟩ : R1p p) = ∑ j ∈ range (n+1), (⟨c j, hc j⟩ : Zp p) • v (n-j) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      change f = _
      rw [ha, heq]
      refine sum_congr rfl fun j _ => ?_
      change _ = (c j) • comb (e (n-j)) (n-j)
      rw [smul_eq_C_mul]
    rw [this]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  exact ⟨Module.Basis.mk hli hsp, fun n => by rw [Module.Basis.mk_apply]⟩

/-- **Lemme 1** : il existe une base de `R_p^1` sur `Z_p` (avec un élément de chaque degré). -/
theorem lemma1 :
    ∃ b : Module.Basis ℕ (Zp p) (R1p p), ∀ n, (b n : ℚ[X]).degree = n := by
  obtain ⟨b, hb⟩ := exists_basis_Zp (p := p) (fun n => α p (kidx p n)) adm_α_kidx
    (fun n => α_zero _)
  refine ⟨b, fun n => ?_⟩
  rw [hb]
  exact comb_degree (by
    rw [α_zero]; exact pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)) n

/-! ## Lemme 4 -/

/-- **Lemme 4** : `g_{k+1,n} ∈ R_p^1` pour `n < p λ_{k+1}`. -/
theorem lemma4 (k n : ℕ) (hn : n < p * lam p (k+1)) :
    comb (fun s => (gseq p (aseq p k) s : ℚ)) n ∈ Rpk p 1 :=
  (comb_mem_R1p_iff _ _).2
    ⟨fun _ _ => intCast_mem _ _, fun _ ht => Bsum_gseq_mem (aseq_good k) (by omega)⟩

/-- La remarque qui suit le lemme 4 : `g_{1,k+1,n} = g_{k+1,n} - f_{k,n-(p-1)λ_{k+1}} ∈ R_p^1`
pour `n ≤ p λ_{k+1}`. -/
theorem lemma_g1 (k n : ℕ) (hn : n ≤ p * lam p (k+1)) :
    comb (fun s => (gseq p (aseq p k) s : ℚ) - shift ((p-1) * lam p (k+1)) (α p k) s) n
      ∈ Rpk p 1 := by
  refine (comb_mem_R1p_iff _ _).2 ⟨fun s _ => sub_mem (intCast_mem _ _) ?_, fun t ht => ?_⟩
  · unfold shift; split_ifs
    · exact intCast_mem _ _
    · exact zero_mem _
  have hj := pred_mul_add (p := p) (lam p (k+1))
  have hpos := lt_lam_succ (p := p) k
  have e : Bsum (fun s => (gseq p (aseq p k) s : ℚ) - shift ((p-1) * lam p (k+1)) (α p k) s) t
      = Bsum (fun s => (gseq p (aseq p k) s : ℚ)) t - Bsum (α p k) (t - (p-1) * lam p (k+1)) := by
    rw [← Bsum_shift]
    simp only [Bsum, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  rw [e]
  rcases Nat.lt_or_ge t (p * lam p (k+1)) with h | h
  · exact sub_mem (Bsum_gseq_mem (aseq_good k) h) ((aseq_good k).integ _ (by omega))
  · obtain rfl : t = p * lam p (k+1) := by omega
    rw [Bsum_gseq_top (aseq_good k),
      show p * lam p (k+1) - (p-1) * lam p (k+1) = lam p (k+1) by omega]
    unfold α
    rw [sub_self]; exact zero_mem _

/-! ## Théorème 1 -/

/-- Le polynôme `Σ_s a_s C(x, n-s)` associé à une suite d'entiers. -/
noncomputable def poly (a : ℕ → ℤ) (n : ℕ) : ℚ[X] := comb (fun s => (a s : ℚ)) n

/-- Le polynôme `g_{k+1,n} = Σ_{s<λ_{k+1}} p a_s C(x, n - ps)` (les termes avec `ps > n` sont nuls). -/
noncomputable def gPoly (p k : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℚ[X] :=
  ∑ s ∈ range (lam p (k+1)), if p * s ≤ n then C (((p:ℤ) * a s : ℤ) : ℚ) * binom (n - p * s) else 0

/-- `f_{i,n-j}`, nul si `j > n`. -/
noncomputable def polySub (a : ℕ → ℤ) (n j : ℕ) : ℚ[X] := if j ≤ n then poly a (n - j) else 0

lemma polySub_eq (a : ℕ → ℤ) (n j : ℕ) :
    polySub a n j = comb (shift j (fun s => (a s : ℚ))) n := by
  unfold polySub poly
  split_ifs with h
  · rw [comb_shift _ h]
  · rw [comb_shift_of_lt _ (by omega)]

lemma poly_gseq {k : ℕ} {a : ℕ → ℤ} (ha : ∀ s, lam p (k+1) ≤ s → a s = 0) (n : ℕ) :
    poly (gseq p a) n = gPoly p k a n := by
  set F : ℕ → ℚ[X] := fun r =>
    if p * r ≤ n then C (((p:ℤ) * a r : ℤ) : ℚ) * binom (n - p * r) else 0 with hF
  set G : ℕ → ℚ[X] := fun s => if s ≤ n then C ((gseq p a s : ℤ) : ℚ) * binom (n - s) else 0 with hG
  have h1 : poly (gseq p a) n = ∑ s ∈ range (p * (n+1)), G s := by
    rw [poly, comb]
    refine (sum_congr rfl fun s hs => ?_).trans
      (sum_subset (range_subset_range.2 (Nat.le_mul_of_pos_left _ hp.out.pos)) fun s _ hs => ?_)
    · rw [mem_range] at hs
      simp only [hG, if_pos (show s ≤ n by omega)]
    · rw [mem_range] at hs
      simp only [hG, if_neg (show ¬ s ≤ n by omega)]
  have h2 : ∑ s ∈ range (p * (n+1)), G s = ∑ r ∈ range (n+1), F r := by
    rw [sum_range_mul_of_dvd hp.out.pos]
    · simp only [hG, hF, gseq_mul]
    · intro s hs
      simp only [hG, gseq_of_not_dvd a hs]
      simp
  have ext : ∀ N, (∀ r, N ≤ r → F r = 0) → ∀ M, N ≤ M →
      ∑ r ∈ range N, F r = ∑ r ∈ range M, F r := fun N h M hM =>
    sum_subset (range_subset_range.2 hM) fun r _ hr => h r (by rw [mem_range] at hr; omega)
  rw [h1, h2]
  change _ = ∑ r ∈ range (lam p (k+1)), F r
  rw [ext (n+1) (fun r hr => ?_) (max (n+1) (lam p (k+1))) (le_max_left _ _),
    ext (lam p (k+1)) (fun r hr => ?_) (max (n+1) (lam p (k+1))) (le_max_right _ _)]
  · simp [hF, ha r hr]
  · have : r ≤ p * r := Nat.le_mul_of_pos_left _ hp.out.pos
    simp only [hF, if_neg (show ¬ p * r ≤ n by omega)]

lemma ord_of_punit {k : ℕ} {y : ℚ} (h : IsPUnit p ((p:ℚ)^(k+1) * y)) :
    padicValRat p y = -((k:ℤ)+1) := by
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hw0 := (inv_mem_of_punit h).1
  have hy : y ≠ 0 := right_ne_zero_of_mul hw0
  have h1 := (mem_Zp_iff_ord_nonneg _).1 h.1
  have h2 : ¬ 0 ≤ padicValRat p ((p:ℚ)^(k+1) * y / p) := fun hc =>
    h.2 ((mem_Zp_iff_ord_nonneg _).2 hc)
  have hself : padicValRat p (p:ℚ) = 1 := padicValRat.self hp.out.one_lt
  rw [padicValRat.div hw0 hp0, hself] at h2
  rw [padicValRat.mul (pow_ne_zero _ hp0) hy, padicValRat.pow, hself] at h1 h2
  push_cast at h1 h2
  omega

/--
**Théorème 1** (Brizolis–Straus). Pour tout nombre premier `p`, il existe des suites d'entiers
`a^(k) = a k` telles que les polynômes
`f_{k,n}(x) = Σ_{s<λ_{k+1}} a^(k)_s C(x, n-s)`, `λ_k ≤ n < λ_{k+1}`,
forment une base de `R_p^1` sur `Z_p`, avec les propriétés (i)–(vi).

(La formule (vi) est énoncée avec `g_{k,n} = Σ p a_s^{(k-1)} C(x, n-ps)`, voir
`theorem1_vi_as_printed_is_false` pour la coquille de l'article. Les indices `k` de (v) et (vi)
sont ici décalés d'une unité : `k+1` au lieu de `k`.)
-/
theorem theorem1 (p : ℕ) [Fact p.Prime] :
    ∃ a : ℕ → ℕ → ℤ,
      -- f_{k,n} ne comporte que les termes s < λ_{k+1}
      (∀ k s, lam p (k+1) ≤ s → a k s = 0) ∧
      -- (i)
      (∀ k, a k 0 = (p:ℤ)^k) ∧
      -- (ii)
      (∀ k, (∀ t ≤ k, ∀ s < mu p k t, (p:ℤ)^t ∣ a k s) ∧ ¬ (p:ℤ) ∣ a k (mu p k 1)) ∧
      -- (iii)
      (∀ k, padicValRat p ((derivative (poly (a k) (lam p (k+1)))).eval 0) = -((k:ℤ)+1)) ∧
      -- (iv)
      (∀ k s, ¬ p ∣ s → a k s = 0) ∧
      -- (v)
      (∀ k s, p * s < (p-1) * lam p (k+1) → a (k+1) (p * s) = p * a k s) ∧
      -- (vi)
      (∀ k, ∃ c : ℕ → ℕ → ℤ, c k ((p-1) * lam p (k+1)) = -1 ∧
        ∀ n, poly (a (k+1)) n = gPoly p k (a k) n
          + ∑ i ∈ range (k+1),
              ∑ j ∈ Ico (p * lam p (k+1) - lam p (i+1)) (lam p (k+2) - lam p (i+1)),
                C (c i j : ℚ) * polySub (a i) n j) ∧
      -- les f_{k,n}, λ_k ≤ n < λ_{k+1}, forment une base de R_p^1 sur Z_p
      (∃ b : Module.Basis ℕ (Zp p) (R1p p),
        ∀ k n, lam p k ≤ n → n < lam p (k+1) → (b n : ℚ[X]) = poly (a k) n) := by
  refine ⟨aseq p, fun k => (aseq_good k).supp, fun k => (aseq_good k).lead,
    fun k => (aseq_good k).cond2, fun k => ?_, fun k => (aseq_good k).sparse,
    fun k => (aseq_step k).five, fun k => ?_, ?_⟩
  · rw [poly, derivative_comb_eval_zero]
    exact ord_of_punit (Bsum_lam_unit (aseq_good k).cond2)
  · obtain ⟨d, hd, hb⟩ := (aseq_step (p := p) k).six
    refine ⟨d, hd, fun n => ?_⟩
    rw [← poly_gseq (aseq_good k).supp]
    simp only [polySub_eq, poly, ← comb_const_mul, ← comb_sum, ← comb_add]
    refine comb_congr fun s _ => ?_
    rw [hb]
    simp only [build, J, shift]
    push_cast
    rfl
  · obtain ⟨b, hb⟩ := exists_basis_Zp (p := p) (fun n => α p (kidx p n)) adm_α_kidx
      (fun n => α_zero _)
    refine ⟨b, fun k n h1 h2 => ?_⟩
    rw [hb, kidx_eq h1 h2]
    rfl

/-- La formule (vi) telle qu'elle est imprimée, `g_{k,n} = Σ p a^{(k-1)}_{ps} C(x, n-ps)`,
est incompatible avec (ii), (iv) et (v) dès `k = 2` : il s'agit d'une coquille. -/
theorem theorem1_vi_as_printed_is_false (p : ℕ) [Fact p.Prime] (a : ℕ → ℕ → ℤ)
    (h2 : ¬ (p:ℤ) ∣ a 1 (mu p 1 1))
    (h4 : ∀ s, ¬ p ∣ s → a 1 s = 0)
    (h5 : ∀ s, p * s < (p-1) * lam p 2 → a 2 (p * s) = p * a 1 s) :
    ¬ ∃ c : ℕ → ℕ → ℤ, ∀ n, poly (a 2) n
        = (∑ s ∈ range (lam p 2),
            if p * s ≤ n then C (((p:ℤ) * a 1 (p * s) : ℤ) : ℚ) * binom (n - p * s) else 0)
          + ∑ i ∈ range 2, ∑ j ∈ Ico (p * lam p 2 - lam p (i+1)) (lam p 3 - lam p (i+1)),
                C (c i j : ℚ) * polySub (a i) n j := by
  rename_i hp
  rintro ⟨c, hc⟩
  have hp2 : 2 ≤ p := hp.out.two_le
  -- la suite `a'` : a'_r = a^{(1)}_{pr} pour r < λ_2
  set a' : ℕ → ℤ := fun r => if r < lam p 2 then a 1 (p * r) else 0 with ha'
  have hg : ∀ n, (∑ s ∈ range (lam p 2),
        if p * s ≤ n then C (((p:ℤ) * a 1 (p * s) : ℤ) : ℚ) * binom (n - p * s) else 0)
      = poly (gseq p a') n := by
    intro n
    rw [poly_gseq (k := 1) (fun s hs => if_neg (show ¬ s < lam p 2 by
      simp only [Nat.reduceAdd] at hs; omega))]
    exact sum_congr rfl fun s hs => by
      rw [mem_range] at hs
      simp only [ha', if_pos hs]
  have hl2 : (lam p 2 : ℤ) = (p:ℤ) * (2 * (p:ℤ) - 1) := by
    rw [lam_succ_cast (p := p) one_le_p 1]; push_cast; ring
  have hmu : (mu p 1 1 : ℤ) = (p:ℤ) * ((p:ℤ) - 1) := by
    rw [mu_cast (p := p) one_le_p (by omega)]; push_cast; ring
  have hmu' : mu p 1 1 = p * (p-1) := by
    have : (mu p 1 1 : ℤ) = ((p * (p-1) : ℕ) : ℤ) := by
      rw [hmu, Nat.cast_mul, Nat.cast_sub (by omega)]; rfl
    exact_mod_cast this
  have hpl : p - 1 < lam p 2 := by
    have : ((p:ℤ) - 1) < lam p 2 := by
      rw [hl2]; nlinarith [(show (2:ℤ) ≤ p by exact_mod_cast hp2)]
    omega
  have hlt : p * (p-1) < (p-1) * lam p 2 := by
    rw [Nat.mul_comm p]
    refine Nat.mul_lt_mul_of_pos_left ?_ (by omega)
    have : (p:ℤ) < lam p 2 := by
      rw [hl2]; nlinarith [(show (2:ℤ) ≤ p by exact_mod_cast hp2)]
    exact_mod_cast this
  set σ := p * (p-1) with hσ
  have key := hc σ
  rw [hg] at key
  have hz : (∑ i ∈ range 2, ∑ j ∈ Ico (p * lam p 2 - lam p (i+1)) (lam p 3 - lam p (i+1)),
      C (c i j : ℚ) * polySub (a i) σ j) = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    have := le_J (p := p) (k := 1) (i := i) (by rw [mem_range] at hi; omega) hj
    simp only [Nat.reduceAdd] at this
    rw [polySub, if_neg (by omega), mul_zero]
  rw [hz, add_zero] at key
  have := comb_inj key σ le_rfl
  have e1 : a 2 σ = gseq p a' σ := by exact_mod_cast this
  rw [hσ, gseq_mul, h5 _ hlt, h4 (p-1)
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)), mul_zero] at e1
  simp only [ha', if_pos hpl, ← hmu'] at e1
  rcases mul_eq_zero.1 e1.symm with h | h
  · exact (show (p:ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero) h
  · apply h2
    rw [hmu', h]
    exact dvd_zero _

end BrizolisStraus
