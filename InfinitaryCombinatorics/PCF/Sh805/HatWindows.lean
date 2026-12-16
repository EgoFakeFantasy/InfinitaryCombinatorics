import InfinitaryCombinatorics.PCF.Sh805.Reservoirs

/-!
# Reading the first-block threshold with the actual generators

The tests refer to the original row rather than a stand-in product.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section ClubContact

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

theorem HighContact.mono (h : a ≤ n) : HighContact k E a i ⊆ HighContact k E n i := by
  rintro U ⟨hu,hcf,τ,ht,hb,hh⟩
  exact ⟨hu,hcf,τ,ht,hb,fun _ hm => hh _ (h.trans hm)⟩

end ClubContact

section MovingReadout

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {ν : J → Cardinal.{u}}

theorem TracePlateau.small_entry (q : TracePlateau k μ G E d)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (x : Point δ × ℕ) : rowArray k x < μ := by
  let _ := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨j,l⟩ := x
  cases l with
  | zero =>
    obtain ⟨t,hjt⟩ := exists_gt j
    obtain ⟨y,hy,hty⟩ := stationary_isCofinal q.stationary t
    exact h.singular.isSuccLimit.succ_lt
      ((omegaStep_le (h.strict (hjt.trans_le hty)) (q.singular y hy)).trans_lt (h.below y))
  | succ n => exact finStep_lt (h.below j) h.singular (n+1)

end MovingReadout

section PrescribedClubRead

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {ν : J → Cardinal.{u}}

theorem CutRowData.pair_small (h : CutRowData k μ G C) :
    #(Point δ × ℕ) ≤ δ := by
  simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0,Point,mk_ord_toType]
  exact (mul_le_mul' le_rfl h.uncountable.le).trans_eq (mul_eq_self h.uncountable.le)

end PrescribedClubRead

section CutHatUnion

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}

def cutHats (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (i : Point δ) : Set (Point δ × ℕ) :=
  {x | ∃ r, x ∈ G (horizontalRow k r i)}

theorem CutRowData.hats_ceiling (h : CutRowData k μ G C) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k n) U) (length τ))
    (ha : U.Eventually fun j => (j,n) ∈ cutHats k G i) :
    τ ≤ horizontalRow k 0 i := by
  obtain ⟨F,hF,hs⟩ := h.cut_test i
  have hm : U.Eventually (fun j => ∃ γ ∈ F, (j,n) ∈ G γ) := by
    refine U.eventually_mono ha ?_
    rintro j ⟨m,hj⟩
    obtain ⟨γ,hγ,h'⟩ := hs m
    exact ⟨γ,hγ,h' hj⟩
  obtain ⟨γ,hγ,hh⟩ := hu.exists_eventually_of_finset_cover
    (P := fun β j => (j,n) ∈ G β) F hm
  have ht' := (readout_tcf_iff (fun j => (j,n)) (rowArray_regular h.aleph)
    (fun t => (h.size t.1).trans (base_lt_horizontalRow k t.2 t.1)) hu _).mpr ht
  exact (h.system.tcf_le_of_mem (hu.pushforward _) ht' hh).trans (hF _ hγ)

end CutHatUnion

section CutHatLevel

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}

theorem CutRowData.short_level (h : CutRowData k μ G C) (q : TracePlateau k μ G E d)
    (hd : δ.IsRegular) (w : CutLaw E i U)
    (ht : HasTrueCofinality (frame (horizontalRow k (n+1)) U) (length τ))
    (hl : τ < finStep (omegaStep (k i)) (n+1)) :
    ∃ m ≥ n, τ = finStep (k i) (m+1) := by
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) w.strict_limit)
  have hs := h.continuous.singular h.strict hlim h.uncountable (h.large i)
  have hb : omegaStep (k i) < μ := (Order.lt_succ _).trans (q.small_entry h hd (i,0))
  have hf := w.lower h.continuous h.strict hlim hs (h.reading (n+1)).regular
    (base_lt_horizontalRow k (n+1)) ht
  exact finite_level_of_row hs hf hl (q.rows n τ (hl.trans (finStep_lt hb h.singular _))
    ⟨U,w.ultra,fun hh => (w.ultra.small_iff_not_eventually _).mp hh
      (U.eventually_mono w.sites fun _ h' => h'.1),ht⟩)

theorem CutRowData.row_hat (h : CutRowData k μ G C) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k n) U) (length τ)) :
    U.Eventually fun j => (j,n) ∈ G τ := by
  have hp (t : Point δ × ℕ) : δ < rowArray k t :=
    (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
  exact ((h.system.readout_iff (rowArray_regular h.aleph)
    (fun t => h.pair_small.trans_lt (hp t)) (fun t => (mk_ord_toType δ).trans_lt (hp t))
    hu.1 (fun j => (j,n))).mp ht).1

end CutHatLevel

section CutHatDuality

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}

theorem CutRowData.jump_hat_iff (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (w : CutLaw E i U)
    (hn : 0 < n)
    (ht : HasTrueCofinality (frame (horizontalRow k (n+1)) U) (length τ)) :
    finStep (omegaStep (k i)) (n+1) ≤ τ ↔
      U.Eventually fun j => (j,n+1) ∉ cutHats k G i := by
  have hl : horizontalRow k 0 i < finStep (omegaStep (k i)) (n+1) :=
    finStep_strictMono _ (Nat.succ_lt_succ hn)
  constructor
  · intro he
    have hs : U.Small (fun j => (j,n+1) ∈ cutHats k G i) :=
      (w.ultra.small_iff_not_eventually _).mpr
        fun hh => (hl.trans_le he).not_ge (h.hats_ceiling w.ultra ht hh)
    exact U.subset_small hs fun _ hj => not_not.mp hj
  intro he
  refine le_of_not_gt fun hh => ?_
  obtain ⟨m,_,rfl⟩ := h.short_level q hd w ht hh
  exact w.ultra.1.not_eventually_of_forall_not (fun _ hj => hj.1 ⟨m+1,hj.2⟩)
    (U.eventually_and he (h.row_hat w.ultra ht))

end CutHatDuality

section CutHatContact

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}

theorem CutRowData.full_iff (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular)
    (ha : d ≤ a) (hp : 0 < a) (w : CutLaw E i U) :
    (∃ τ, FullRowsOn k U i a τ) ↔
      ∀ n ≥ a, U.Eventually (fun j => (j,n+1) ∉ cutHats k G i) := by
  constructor
  · rintro ⟨τ,_,_,hh⟩ n hn
    obtain ⟨ν,_,ht,hl⟩ := hh n hn
    exact (h.jump_hat_iff q hd w (hp.trans_le hn) ht).mp hl
  intro hu
  obtain ⟨τ,hτ,ht⟩ := (h.reading 0).realize w.ultra
  have hall (n : ℕ) (hn : a ≤ n) : ∃ ν ≤ τ,
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν) ∧
        finStep (omegaStep (k i)) (n+1) ≤ ν := by
    obtain ⟨ν,_,hv⟩ := (h.reading (n+1)).realize w.ultra
    exact ⟨ν,q.pure_le_terminal h.aleph h.size h.system w ht (ha.trans hn) hv,hv,
      (h.jump_hat_iff q hd w (hp.trans_le hn) hv).mpr (hu n hn)⟩
  refine ⟨τ,ht,lt_of_le_of_ne (le_of_not_gt ?_) ?_,hall⟩
  · intro hl
    obtain ⟨n,hn⟩ := below_omegaStep hl
    obtain ⟨ν,hv,_,hν⟩ := hall (max a n) (le_max_left _ _)
    exact hn.not_ge ((((finStep_strictMono _).monotone
      (Nat.succ_le_succ (le_max_right a n))).trans hν).trans hv)
  exact fun he =>
    (omegaStep_singular ((h.aleph i).trans (lt_omegaStep _).le)).not_isRegular (he.symm ▸ hτ)

end CutHatContact

end InfinitaryCombinatorics.PCF
