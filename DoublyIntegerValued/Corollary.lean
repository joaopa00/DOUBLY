/-
  Partie 4 : corollaire 1, tables I et II, remarque de l'introduction.
-/
import DoublyIntegerValued.Main
import Mathlib.Data.Nat.ChineseRemainder

open Polynomial Finset

namespace BrizolisStraus

/-- `q` est un entier. -/
abbrev IsInt (q : ℚ) : Prop := q ∈ (Int.castRingHom ℚ).range

lemma isInt_iff_den (q : ℚ) : IsInt q ↔ q.den = 1 := by
  constructor
  · rintro ⟨z, rfl⟩; exact Rat.den_intCast z
  · intro h; exact ⟨q.num, Rat.coe_int_num_of_den_eq_one h⟩

lemma comb_mem_R1_iff (a : ℕ → ℚ) (n : ℕ) :
    comb a n ∈ R1 ↔ (∀ s ≤ n, IsInt (a s)) ∧ (∀ t ≤ n, IsInt (Bsum a t)) := by
  simp only [IsInt, mem_int_iff]
  rw [mem_R1_iff_forall]
  simp only [comb_mem_R1p_iff, Adm]
  constructor
  · intro h
    exact ⟨fun s hs p _ => (h p).1 s hs, fun t ht p _ => (h p).2 t ht⟩
  · intro h p _
    exact ⟨fun s hs => h.1 s hs p, fun t ht => h.2 t ht p⟩

/-- Les nombres premiers `≤ n`. -/
def primesLe (n : ℕ) : Finset ℕ := (range (n+1)).filter Nat.Prime

/-- Le coefficient dominant `Π_p p^{k(p,n)}` (pour `p > n` on a `k(p,n) = 0`). -/
def L (n : ℕ) : ℕ := ∏ p ∈ primesLe n, p ^ kidx p n

lemma mem_primesLe {p n : ℕ} : p ∈ primesLe n ↔ p ≤ n ∧ p.Prime := by
  rw [primesLe, mem_filter, mem_range, Nat.lt_succ_iff]

lemma kidx_of_lt {p n : ℕ} [Fact p.Prime] (h : n < p) : kidx p n = 0 :=
  kidx_eq (by simp) (by rwa [lam_one])

lemma L_pos (n : ℕ) : 0 < L n :=
  prod_pos fun _ hp => pow_pos (mem_primesLe.1 hp).2.pos _

lemma not_dvd_prod {p n : ℕ} (hp : p.Prime) (s : Finset ℕ) (hs : s ⊆ primesLe n) (h : p ∉ s) :
    ¬ p ∣ ∏ q ∈ s, q ^ kidx q n := by
  intro hd
  obtain ⟨q, hq, hdq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hd
  have := (Nat.prime_dvd_prime_iff_eq hp (mem_primesLe.1 (hs hq)).2).1 (hp.dvd_of_dvd_pow hdq)
  exact h (this ▸ hq)

/-- Décomposition `L n = p^{k(p,n)} m` avec `p ∤ m`. -/
lemma L_split (p n : ℕ) [hp : Fact p.Prime] : ∃ m, L n = p ^ kidx p n * m ∧ ¬ p ∣ m := by
  by_cases h : p ∈ primesLe n
  · exact ⟨_, (mul_prod_erase _ _ h).symm,
      not_dvd_prod hp.out _ (erase_subset _ _) (notMem_erase _ _)⟩
  · refine ⟨L n, ?_, not_dvd_prod hp.out _ Subset.rfl h⟩
    have : n < p := by
      by_contra hc
      exact h (mem_primesLe.2 ⟨by omega, hp.out⟩)
    rw [kidx_of_lt this, pow_zero, one_mul]

/-- Existence, par le théorème chinois, d'un élément de `R^1` de degré `n` et de coefficient
dominant `L n`. -/
lemma exists_global (n : ℕ) : ∃ a : ℕ → ℤ, a 0 = L n ∧ poly a n ∈ R1 := by
  classical
  -- les solutions locales
  let A : ℕ → ℕ → ℤ := fun p s =>
    if h : p.Prime then (haveI : Fact p.Prime := ⟨h⟩; aseq p (kidx p n) s) else 0
  let m : ℕ → ℕ := fun p => L n / p ^ kidx p n
  let r : ℕ → ℕ → ℕ := fun s p => (((m p : ℤ) * A p s) % ((p^n : ℕ) : ℤ)).toNat
  have hne : ∀ p ∈ primesLe n, p ^ n ≠ 0 := fun p hp => pow_ne_zero _ (mem_primesLe.1 hp).2.ne_zero
  have hco : Set.Pairwise (primesLe n : Set ℕ) (Function.onFun Nat.Coprime fun p => p ^ n) := by
    intro p hp q hq hpq
    exact Nat.Coprime.pow _ _
      ((Nat.coprime_primes (mem_primesLe.1 hp).2 (mem_primesLe.1 hq).2).2 hpq)
  let x : ℕ → ℕ := fun s => (Nat.chineseRemainderOfFinset (r s) (fun p => p^n) (primesLe n) hne hco).1
  have hx : ∀ s, ∀ p ∈ primesLe n, x s ≡ r s p [MOD p^n] := fun s =>
    (Nat.chineseRemainderOfFinset (r s) (fun p => p^n) (primesLe n) hne hco).2
  let a : ℕ → ℤ := fun s => if s = 0 then (L n : ℤ) else x s
  have ha0 : a 0 = L n := if_pos rfl
  refine ⟨a, ha0, (comb_mem_R1_iff _ _).2 ⟨fun s _ => ⟨a s, rfl⟩, fun t ht => ?_⟩⟩
  rw [IsInt, mem_int_iff]
  intro p hp
  by_cases hmem : p ∈ primesLe n
  swap
  · have hnp : n < p := by
      by_contra hc
      exact hmem (mem_primesLe.2 ⟨by omega, hp.out⟩)
    refine sum_mem fun s hs => mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_
    rw [mem_range] at hs
    rw [div_eq_mul_inv]
    exact mul_mem (intCast_mem _ _)
      (inv_natCast_mem (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  have hA : ∀ s, A p s = aseq p (kidx p n) s := fun s => dif_pos hp.out
  have hLm : L n = p ^ kidx p n * m p := by
    obtain ⟨c, hc, _⟩ := L_split p n
    simp only [m]
    rw [hc, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)]
  have hcong : ∀ s, ((p^n : ℕ) : ℤ) ∣ a s - (m p : ℤ) * A p s := by
    intro s
    by_cases hs : s = 0
    · subst hs
      rw [ha0, hA, (aseq_good (p := p) _).lead, hLm]
      push_cast
      rw [mul_comm, sub_self]
      exact dvd_zero _
    have h1 : a s = x s := if_neg hs
    have h2 : ((r s p : ℕ) : ℤ) = ((m p : ℤ) * A p s) % ((p^n : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hne p hmem))
    have h3 := Int.natCast_modEq_iff.2 (hx s p hmem)
    rw [h2] at h3
    have h4 := h3.trans (Int.mod_modEq _ _)
    rw [h1]
    exact Int.ModEq.dvd h4.symm
  choose e he using hcong
  have hsplit : (fun s => (a s : ℚ))
      = fun s => (m p : ℚ) * α p (kidx p n) s + (((p^n : ℕ) : ℤ) * e s : ℤ) := by
    funext s
    have : a s = (m p : ℤ) * aseq p (kidx p n) s + ((p^n : ℕ) : ℤ) * e s := by
      rw [← he, hA]; ring
    rw [this, α]; push_cast; ring
  rw [hsplit, Bsum_add, Bsum_const_mul]
  refine add_mem (mul_mem (natCast_mem _ _) ((adm_α_kidx n).2 t ht)) ?_
  refine sum_mem fun s hs => mul_mem (pow_mem (neg_mem (one_mem _)) _) ?_
  rw [mem_range] at hs
  have hnd : ¬ p ^ (n + 0 + 1) ∣ t - s := by
    refine Nat.not_dvd_of_pos_of_lt (by omega) ?_
    exact lt_of_le_of_lt (show t - s ≤ n by omega)
      ((Nat.lt_pow_self hp.out.one_lt).trans_le (Nat.pow_le_pow_right hp.out.pos (by omega)))
  have := frac_mem (p := p) (a := ((p^n : ℕ) : ℤ) * e s) (d := t - s) (v := n) (M := 0)
    (by push_cast; exact dvd_mul_right _ _) hnd
  simpa only [pow_zero, one_mul] using this

/-- Version globale du lemme 3 : `L n` divise le coefficient dominant. -/
lemma L_dvd_lead (n : ℕ) (a : ℕ → ℚ) (h : comb a n ∈ R1) : IsInt (a 0 / L n) := by
  rw [IsInt, mem_int_iff]
  intro p hp
  have hadm := (comb_mem_R1p_iff _ _).1 ((mem_R1_iff_forall _).1 h p)
  obtain ⟨m, hm, hnd⟩ := L_split p n
  have : a 0 / (L n : ℚ) = a 0 / (p:ℚ)^(kidx p n) * (m:ℚ)⁻¹ := by
    rw [hm]; push_cast; rw [div_mul_eq_div_div, div_eq_mul_inv _ (m:ℚ)]
  rw [this]
  exact mul_mem (leading_dvd n a hadm) (inv_natCast_mem hnd)

/-- Toute famille d'éléments de `R^1` de coefficients dominants `L n` est une base sur `ℤ`. -/
theorem exists_basis_Z (e : ℕ → ℕ → ℤ) (h0 : ∀ n, e n 0 = L n) (he : ∀ n, poly (e n) n ∈ R1) :
    ∃ b : Module.Basis ℕ ℤ R1, ∀ n, (b n : ℚ[X]) = poly (e n) n := by
  have hL : ∀ n, (L n : ℚ) ≠ 0 := fun n => by exact_mod_cast (L_pos n).ne'
  let v : ℕ → R1 := fun n => ⟨poly (e n) n, he n⟩
  have hli : LinearIndependent ℤ v := by
    apply LinearIndependent.of_comp R1.subtype
    have := comb_linearIndependent (e := fun n s => (e n s : ℚ))
      (fun n => by rw [h0]; exact_mod_cast (L_pos n).ne')
    refine this.restrict_scalars ?_
    intro x y h
    simpa using h
  have span : ∀ n (a : ℕ → ℚ), comb a n ∈ R1 → comb a n ∈ Submodule.span ℤ
      (Set.range fun n => poly (e n) n) := by
    intro n
    induction n with
    | zero =>
      intro a ha
      obtain ⟨c, hc⟩ := L_dvd_lead 0 a ha
      have : comb a 0 = c • poly (e 0) 0 := by
        rw [poly, comb_zero, comb_zero, h0, zsmul_eq_mul, ← C_eq_intCast, ← C_mul]
        change (c:ℚ) = _ at hc
        rw [show (c:ℚ) = a 0 / L 0 from hc, Int.cast_natCast, div_mul_cancel₀ _ (hL 0)]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | succ n ih =>
      intro a ha
      obtain ⟨c, hc⟩ := L_dvd_lead (n+1) a ha
      change (c:ℚ) = _ at hc
      set b : ℕ → ℚ := fun s => a s - c * (e (n+1) s : ℚ) with hb
      have hb0 : b 0 = 0 := by
        simp only [hb, h0, hc, Int.cast_natCast]
        rw [div_mul_cancel₀ _ (hL _), sub_self]
      have hbc : comb b (n+1) = comb a (n+1) - c • poly (e (n+1)) (n+1) := by
        rw [hb, comb_sub, comb_const_mul, zsmul_eq_mul, C_eq_intCast, poly]
      have hmem : comb b (n+1) ∈ R1 := by
        rw [hbc]; exact sub_mem ha (R1.smul_mem c (he _))
      rw [comb_drop hb0] at hmem
      have := ih _ hmem
      rw [← comb_drop hb0, hbc] at this
      have h2 := add_mem this (Submodule.smul_mem _ c
        (Submodule.subset_span (R := ℤ) (s := Set.range fun n => poly (e n) n) ⟨n+1, rfl⟩))
      rwa [sub_add_cancel] at h2
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rintro ⟨f, hf⟩ -
    obtain ⟨a, ha⟩ := exists_comb f.natDegree f le_rfl
    have h1 := span _ a (ha ▸ hf)
    rw [← ha] at h1
    have h2 : Submodule.map R1.subtype (Submodule.span ℤ (Set.range v))
        = Submodule.span ℤ (Set.range fun n => poly (e n) n) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [← h2] at h1
    obtain ⟨y, hy, hyf⟩ := h1
    have : y = ⟨f, hf⟩ := Subtype.ext hyf
    rwa [← this]
  exact ⟨Module.Basis.mk hli hsp, fun n => by rw [Module.Basis.mk_apply]⟩

/-- **Corollaire 1** : `R^1` possède une base sur `ℤ` de la forme
`f_n = Π_p p^{k(p,n)} C(x,n) + Σ_{s=1}^n a_s^{(n)} C(x,n-s)`. -/
theorem corollary1 :
    ∃ a : ℕ → ℕ → ℤ, (∀ n, a n 0 = ∏ p ∈ (range (n+1)).filter Nat.Prime, (p:ℤ) ^ kidx p n) ∧
      ∃ b : Module.Basis ℕ ℤ R1, ∀ n, (b n : ℚ[X]) = poly (a n) n := by
  choose a h0 hm using exists_global
  refine ⟨a, fun n => ?_, exists_basis_Z a h0 hm⟩
  rw [h0, L]; push_cast; rfl

/-! ## Tables I et II -/

/-- La suite donnée par une liste (complétée par des zéros). -/
def ofList (l : List ℤ) : ℕ → ℤ := fun s => l.getD s 0

lemma table_mem (p : ℕ) [Fact p.Prime] (l : List ℤ) (N : ℕ)
    (h : ∀ t < N+1, ¬ p ∣ (Bsum (fun s => (ofList l s : ℚ)) t).den) :
    ∀ n ≤ N, poly (ofList l) n ∈ Rpk p 1 := fun n hn =>
  (comb_mem_R1p_iff _ _).2 ⟨fun _ _ => intCast_mem _ _, fun t ht => h t (by omega)⟩

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Table I** : les polynômes indiqués sont dans `R_p^1` dans les intervalles annoncés. -/
theorem tableI :
    (∀ n < 2, poly (ofList [1]) n ∈ Rpk 2 1) ∧
    (∀ n, 2 ≤ n → n < 6 → poly (ofList [2,0,1]) n ∈ Rpk 2 1) ∧
    (∀ n, 6 ≤ n → n < 12 → poly (ofList [4,0,0,0,2]) n ∈ Rpk 2 1) ∧
    (∀ n < 3, poly (ofList [1]) n ∈ Rpk 3 1) ∧
    (∀ n, 3 ≤ n → n < 12 → poly (ofList [3,0,0,0,0,0,-1]) n ∈ Rpk 3 1) ∧
    (∀ n < 5, poly (ofList [1]) n ∈ Rpk 5 1) ∧
    (∀ n, 5 ≤ n → n < 25 → poly (ofList [5]) n ∈ Rpk 5 1) ∧
    (∀ n < 7, poly (ofList [1]) n ∈ Rpk 7 1) ∧
    (∀ n, 7 ≤ n → n < 49 → poly (ofList [7]) n ∈ Rpk 7 1) := by
  refine ⟨fun n h => table_mem 2 _ 1 (by decide +kernel) n (by omega),
    fun n _ h => table_mem 2 _ 5 (by decide +kernel) n (by omega),
    fun n _ h => table_mem 2 _ 11 (by decide +kernel) n (by omega),
    fun n h => table_mem 3 _ 2 (by decide +kernel) n (by omega),
    fun n _ h => table_mem 3 _ 11 (by decide +kernel) n (by omega),
    fun n h => table_mem 5 _ 4 (by decide +kernel) n (by omega),
    fun n _ h => table_mem 5 _ 24 (by decide +kernel) n (by omega),
    fun n h => table_mem 7 _ 6 (by decide +kernel) n (by omega),
    fun n _ h => table_mem 7 _ 48 (by decide +kernel) n (by omega)⟩

/-- **Table II corrigée** (`f₉` et `f₁₀` : signe du dernier terme rectifié). -/
def tableII : ℕ → ℕ → ℤ
  | 0 => ofList [1]
  | 1 => ofList [1]
  | 2 => ofList [2]
  | 3 => ofList [6]
  | 4 => ofList [6,0,1]
  | 5 => ofList [30,0,3]
  | 6 => ofList [60]
  | 7 => ofList [420]
  | 8 => ofList [420,0,0,0,6]
  | 9 => ofList [420,0,0,0,-30,0,-2]
  | 10 => ofList [420,0,0,0,30,0,4]
  | _ => 0

lemma tableII_lead : ∀ n < 11, tableII n 0 = (L n : ℤ) := by decide +kernel

lemma tableII_check : ∀ n < 11, ∀ t < n+1, (Bsum (fun s => (tableII n s : ℚ)) t).den = 1 := by
  decide +kernel

lemma tableII_mem (n : ℕ) (hn : n < 11) : poly (tableII n) n ∈ R1 :=
  (comb_mem_R1_iff _ _).2 ⟨fun s _ => ⟨tableII n s, rfl⟩,
    fun t ht => (isInt_iff_den _).2 (tableII_check n hn t (by omega))⟩

/-- La table II corrigée donne les onze premiers éléments d'une base de `R^1` sur `ℤ`. -/
theorem tableII_basis :
    ∃ b : Module.Basis ℕ ℤ R1, ∀ n ≤ 10, (b n : ℚ[X]) = poly (tableII n) n := by
  choose a h0 hm using exists_global
  obtain ⟨b, hb⟩ := exists_basis_Z (fun n => if n < 11 then tableII n else a n)
    (fun n => by
      split_ifs with h
      · exact tableII_lead n h
      · exact h0 n)
    (fun n => by
      split_ifs with h
      · exact tableII_mem n h
      · exact hm n)
  exact ⟨b, fun n hn => by rw [hb, if_pos (by omega)]⟩

/-- Les polynômes `f₉` et `f₁₀` tels qu'imprimés dans la table II ne sont pas dans `R^1`. -/
theorem tableII_printed_f9_f10_false :
    poly (ofList [420,0,0,0,-30,0,2]) 9 ∉ R1 ∧ poly (ofList [420,0,0,0,30,0,-4]) 10 ∉ R1 := by
  have key : ∀ (l : List ℤ) (n : ℕ), 9 ≤ n → (Bsum (fun s => (ofList l s : ℚ)) 9).den ≠ 1 →
      poly (ofList l) n ∉ R1 := fun l n hn h hc =>
    h ((isInt_iff_den _).1 (((comb_mem_R1_iff _ _).1 hc).2 9 hn))
  exact ⟨key _ _ le_rfl (by decide +kernel), key _ _ (by omega) (by decide +kernel)⟩

/-! ## Remarque de l'introduction -/

lemma Δ_iterate_binom (m i : ℕ) :
    (Δ^[m] (binom i)).eval 0 = if i = m then 1 else 0 := by
  induction m generalizing i with
  | zero => simp [binom_eval_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    cases i with
    | zero =>
      have h0 : Δ (binom 0) = 0 := by simp [Δ]
      have : ∀ k, Δ^[k] (0 : ℚ[X]) = 0 := fun k =>
        Function.iterate_fixed (by simp [Δ]) k
      rw [h0, this, if_neg (by omega), eval_zero]
    | succ i => rw [Δ_binom_succ, ih]; simp

/-- Le `m`-ième coefficient de Newton `Δ^m f(0)`, morphisme additif. -/
noncomputable def newton (m : ℕ) : ℚ[X] →+ ℚ where
  toFun f := (Δ^[m] f).eval 0
  map_zero' := by
    have : Δ^[m] (0 : ℚ[X]) = 0 := Function.iterate_fixed (by simp [Δ]) m
    rw [this, eval_zero]
  map_add' f g := by
    have : ∀ k f g, Δ^[k] (f + g) = Δ^[k] f + Δ^[k] g := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro f g
        simp only [Function.iterate_succ_apply]
        rw [← ih]; congr 1; simp only [Δ, add_comp]; ring
    rw [this, eval_add]

lemma newton_binom (m i : ℕ) : newton m (binom i) = if i = m then 1 else 0 :=
  Δ_iterate_binom m i

lemma Δ_iterate_comb (k n : ℕ) (a : ℕ → ℚ) : Δ^[k] (comb a (n+k)) = comb a n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ← Nat.add_assoc, Δ_comb_succ, ih]

lemma newton_comb (m : ℕ) (a : ℕ → ℚ) : newton m (comb a m) = a 0 := by
  have h := Δ_iterate_comb m 0 a
  rw [Nat.zero_add] at h
  change (Δ^[m] (comb a m)).eval 0 = a 0
  rw [h, comb_eval_zero]

/-- Il n'existe pas de base de `R^1` sur `ℤ` formée de multiples entiers des `C(x,n)`. -/
theorem no_basis_of_binomial_multiples :
    ¬ ∃ (b : Module.Basis ℕ ℤ R1) (m : ℕ → ℤ), ∀ n, (b n : ℚ[X]) = m n • binom n := by
  rintro ⟨b, m, hb⟩
  have hsingle : ∀ n, m n • binom n = poly (ofList [m n]) n := by
    intro n
    rw [poly, comb, sum_eq_single 0]
    · simp [ofList, zsmul_eq_mul]
    · intro s _ hs
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [ofList]
    · simp
  have h4 : poly (ofList [m 4]) 4 ∈ R1 := by
    rw [← hsingle, ← hb]; exact (b 4).2
  have hB := ((comb_mem_R1_iff _ _).1 h4).2
  have e3 : Bsum (fun s => (ofList [m 4] s : ℚ)) 3 = (m 4 : ℚ) / 3 := by
    simp [Bsum, sum_range_succ, ofList]
  have e4 : Bsum (fun s => (ofList [m 4] s : ℚ)) 4 = -((m 4 : ℚ) / 4) := by
    rw [Bsum, sum_range_succ', sum_eq_zero]
    · simp [ofList]; norm_num
    · intro s _; simp [ofList]
  obtain ⟨u, hu⟩ := hB 3 (by omega)
  obtain ⟨w, hw⟩ := hB 4 le_rfl
  rw [e3] at hu
  rw [e4] at hw
  have h3 : (3:ℤ) ∣ m 4 := ⟨u, by
    have : (m 4 : ℚ) = 3 * (u:ℚ) := by
      change (u:ℚ) = _ at hu; rw [hu]; ring
    exact_mod_cast this⟩
  have h4' : (4:ℤ) ∣ m 4 := ⟨-w, by
    have : (m 4 : ℚ) = 4 * -(w:ℚ) := by
      change (w:ℚ) = _ at hw; rw [hw]; ring
    exact_mod_cast this⟩
  have h12 : (12:ℤ) ∣ m 4 := by omega
  -- le quatrième coefficient de Newton
  let ψ : R1 →+ ℚ := (newton 4).comp R1.subtype.toAddMonoidHom
  have hψdef : ∀ g : R1, ψ g = newton 4 (g : ℚ[X]) := fun _ => rfl
  have hψ : ∀ n, ψ (b n) = if n = 4 then (m 4 : ℚ) else 0 := by
    intro n
    rw [hψdef, hb, map_zsmul, newton_binom]
    split_ifs with h
    · subst h; simp
    · simp
  let f : R1 := ⟨poly (tableII 4) 4, tableII_mem 4 (by omega)⟩
  have hf : ψ f = 6 := by
    rw [hψdef]
    change newton 4 (comb (fun s => (tableII 4 s : ℚ)) 4) = 6
    rw [newton_comb]
    simp [tableII, ofList]
  have hrepr : ψ f = (b.repr f 4 : ℚ) * m 4 := by
    conv_lhs => rw [← b.linearCombination_repr f]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp only [map_zsmul, hψ, smul_ite, smul_zero, sum_ite_eq', zsmul_eq_mul]
    split_ifs with h
    · rfl
    · rw [Finsupp.notMem_support_iff.1 h]; simp
  rw [hf] at hrepr
  have : (6:ℤ) = b.repr f 4 * m 4 := by exact_mod_cast hrepr
  have : (12:ℤ) ∣ 6 := this ▸ Dvd.dvd.mul_left h12 _
  omega

end BrizolisStraus
