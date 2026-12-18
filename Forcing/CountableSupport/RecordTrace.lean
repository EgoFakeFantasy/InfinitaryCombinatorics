import RecordReal
import TraceReflection

/-! Diagonalization after reflecting the terminal sections and interval requests. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace GroupwiseTrees
open YesMetaZFC.SetTheory.Descriptive YesMetaZFC.SetTheory.Combinatorics
open Characteristics.Groupwise
variable {w A T B R S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W κ γ δ α : M.Domain}

section
variable (M : Structure.{u})

set_predicate Sections_d / sections_m (w k F) in M :=
  ⟪∀ i ∈ k, ∀ X, infiniteReal_sat_l(w,X) → ∃ Y, infiniteReal_sat_l(w,Y) ∧
    entry_sat_l(i,Y,F) ∧ containsBlocks_sat_l(w,X,Y)⟫

set_predicate Diagonal_d / diagonal_m (w k) in M :=
  ⟪∀ F, sections_sat_l(w,k,F) → ∃ X, infiniteReal_sat_l(w,X) ∧
    ∀ i ∈ k, ∃ Y, entry_sat_l(i,Y,F) ∧ ∃ n ∈ w, ∀ m ∈ X, n ∈ m → m ∈ Y⟫

end

include Z in
/-- The relation used as a parameter of the reflection theorem. -/
theoremₛ requests (w : M.Domain) :
    ∃ Q, ∀ X Y, M.MemberSubset X w →
      (Entry_d M X Y Q ↔ InfiniteReal_d M w Y ∧ ContainsBlocks_d M w X Y) := by
  obtainₛ P,power := ⟪𝒫(w)⟫
  obtainₛ Q,graph,edge := ⟪X,Y ∈ P | infiniteReal_sat_l(w,Y) ∧ containsBlocks_sat_l(w,X,Y)⟫ using pairs
  exact ⟨Q,fun X Y sub => (edge X Y).trans ⟨fun h => h.2.2,fun h =>
    ⟨(power X).mpr sub,(power Y).mpr h.1.1,h⟩⟩⟩

/-- Endpoints are elements of the old partition, and the whole
interval belongs to the earlier model too. -/
theorem reflect_blocks {N : Structure.{u}} (e : M.Domain → N.Domain)
    (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    (hit : ContainsBlocks_d N (e w) (e X) (e Y)) : ContainsBlocks_d M w X Y := by
  have mem {x y} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  intro n hn
  obtain_dep ⟨u,hu,v,hv,nu,uv,inside⟩ := hit _ (mem.mpr hn)
  obtain ⟨a,ha,rfl⟩ := (full X u).mp hu
  obtain ⟨b,hb,rfl⟩ := (full X v).mp hv
  exact ⟨a,ha,b,hb,mem.mp nu,mem.mp uv,fun t tb ta =>
    mem.mp (inside _ (mem.mpr tb) (fun h => ta (mem.mp h)))⟩

theoremₛ meet_reflected {N : Structure.{u}} (zfc : N.Models ZFC)
    (hw : M.IsOmega w) (pos : Pruning pairs w A T B R S)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    {H : N.Domain} (sub : N.MemberSubset H (e A))
    (gen : Generic_d M A T A (fun q => N.mem (e q) H))
    {k F Q : N.Domain} (dense : Sections_d N (e w) k F)
    (read : ∀ X Y, N.MemberSubset X (e w) →
      (Entry_d N X Y Q ↔ InfiniteReal_d N (e w) Y ∧ ContainsBlocks_d N (e w) X Y))
    (refl : RowTrace.Reflects M N e (e w) k F Q) :
    ∃ X, InfiniteReal_d N (e w) X ∧
      ∀ i, N.mem i k → ∃ Y, Entry_d N i Y F ∧ Mathias.Almost N (e w) X Y := by
  obtain_dep ⟨X,big,all⟩ := real Z zfc hw pos e inj full sub gen
  refine ⟨X,big,fun i hi => ?_⟩
  obtain_dep ⟨L,law⟩ := refl i hi
  obtain_dep ⟨B,hb,below⟩ := all L (by
    intro U inf
    have ui := (CountableSupport.infinite_iff e inj full).mpr inf
    obtain_dep ⟨Y,yi,iy,yu⟩ := dense i hi (e U) ui
    obtain_dep ⟨D,hd,hit⟩ := (law U).2 ui.1 ⟨Y,yi.1,iy,(read _ _ ui.1).mpr ⟨yi,yu⟩⟩
    exact ⟨D,hd,reflect_blocks e inj full ((read _ _ ui.1).mp hit).2⟩)
  exact ⟨e B,((law B).1.mp hb).2,below⟩

end GroupwiseTrees
end InfinitaryCombinatorics.CountableSupport
