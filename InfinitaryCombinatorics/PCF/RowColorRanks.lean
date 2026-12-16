import InfinitaryCombinatorics.PCF.CutColorReturn

/-!
# A stationary palette of cuts and its hereditary minimality
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
def rowColors (c : Point δ → L) (S : Set (Point δ)) : Set L :=
  {t | PcfProject.Stationary {i ∈ S | c i = t}}

theorem rowColors.mono (hs : S ⊆ T) : rowColors c S ⊆ rowColors c T :=
  fun _ hx => stationary_mono (fun _ hi => ⟨hs hi.1,hi.2⟩) hx

theorem rowColors.mod_club (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (h : ¬ PcfProject.Stationary (S \ T)) : rowColors c S ⊆ rowColors c T := by
  intro l hl
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  refine stationary_mono ?_ (stationary_diff_of_nonstationary hco hl h)
  intro i hi
  exact ⟨Classical.byContradiction fun h' => hi.2 ⟨hi.1.1,h'⟩,hi.1.2⟩

theorem rowColors.exists_minimum [Fintype L] (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (c : Point δ → L) (R : Set (Point δ) → Set (Point δ)) :
    ∃ S : Set (Point δ), PcfProject.Stationary S ∧
      ∀ T, PcfProject.Stationary T → ¬ rowColors c (R T) ⊂ rowColors c (R S) := by
  classical
  letI := point_nonempty hd
  let p (n : ℕ) := ∃ S : Set (Point δ), PcfProject.Stationary S ∧ (rowColors c (R S)).ncard = n
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  have hex : ∃ n, p n := ⟨_,univ,univ_stationary hco,rfl⟩
  obtain ⟨S,hS,hc⟩ := Nat.find_spec hex
  refine ⟨S,hS,fun T ht h => ?_⟩
  exact (Nat.find_min' hex ⟨T,ht,rfl⟩).not_gt
    ((Set.ncard_lt_ncard h (Set.toFinite _)).trans_eq hc)

end InfinitaryCombinatorics.PCF
