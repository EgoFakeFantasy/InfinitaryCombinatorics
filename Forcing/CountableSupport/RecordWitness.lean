import RecordTree
import RecordDigits

/-! Witnesses for strict record values and their transport between stages. -/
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

/-- All nodes of p are comparable with the displayed node t.
Thus every stronger condition also contains t. -/
set_predicate Seen_d / seen_m (w p x) in M :=
  ⟪∃ t ∈ p, peak_sat_l(w,t,x) ∧ ∀ u ∈ p, u ⊆ t ∨ t ⊆ u⟫

set_predicate Late_d / late_m (w n p) in M :=
  ⟪∃ x ∈ w, n ∈ x ∧ seen_sat_l(w,p,x)⟫

end

theoremₛ seen_dense (hw : M.IsOmega w) (pos : Pruning pairs w A T B R S)
    {G : M.Domain → Prop} (gen : Generic_d M A T A G) (hn : M.mem n w) :
    ∃ q, G q ∧ Late_d M w n q := by
  let ρ := ((Definable.nilEnv w).push w).push n
  let φ : UnarySchema 2 := { code := closedₛ late_m (.bound 2) (.bound 1) .newest }
  have read q : φ.denote ρ q ↔ Late_d M w n q :=
    readₛ late_sat_l M Z.1 (ρ.push q) (.bound 2) (.bound 1) .newest
  suffices ∃ q, G q ∧ φ.denote ρ q by
    obtain_dep ⟨q,hq,ok⟩ := this
    exact ⟨q,hq,(read q).mp ok⟩
  apply Mathias.meet Z gen φ ρ
  intro p hp
  obtain_dep ⟨t,ht,x,hx,nx,peak⟩ := new_record Z hw pos hp hn
  obtain_dep ⟨q,hq,sub,guide⟩ := pos.cone p t hp ht
  have tq := vertex Z hw pos hq ((tree Z pos hp).1.1 t ht) guide
  exact ⟨q,hq,(pos.edge q p).mpr ⟨hq,hp,sub⟩,(read q).mpr ⟨x,hx,nx,t,tq,peak,guide⟩⟩

section
variable {N : Structure.{u}} (zfc : N.Models ZFC)
  (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
include Z zfc inj full

theoremₛ peak_iff : Peak_d N (e w) (e t) (e x) ↔ Peak_d M w t x := by
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) zfc.1
  constructor
  · rintro ⟨k,hk,kx,smaller⟩
    obtain ⟨i,hi,rfl⟩ := (full w k).mp hk
    refine ⟨i,hi,(edge _ _ _).mpr kx,fun j ji => ?_⟩
    obtain_dep ⟨v,hv,jv⟩ := smaller _ (mem.mpr ji)
    obtain ⟨y,hy,rfl⟩ := (full x v).mp hv
    exact ⟨y,hy,(edge _ _ _).mpr jv⟩
  rintro ⟨i,hi,ix,smaller⟩
  refine ⟨e i,mem.mpr hi,(edge _ _ _).mp ix,fun k hk => ?_⟩
  obtain ⟨j,ji,rfl⟩ := (full i k).mp hk
  obtain_dep ⟨y,hy,jy⟩ := smaller j ji
  exact ⟨e y,mem.mpr hy,(edge _ _ _).mp jy⟩

theoremₛ seen_iff : Seen_d N (e w) (e p) (e x) ↔ Seen_d M w p x := by
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  constructor
  · rintro ⟨s,hs,peak,guide⟩
    obtain ⟨t,ht,rfl⟩ := (full p s).mp hs
    refine ⟨t,ht,(peak_iff Z zfc e inj full).mp peak,fun u hu => ?_⟩
    exact (guide _ (mem.mpr hu)).imp (subset_iff e inj full).mp (subset_iff e inj full).mp
  rintro ⟨t,ht,peak,guide⟩
  refine ⟨e t,mem.mpr ht,(peak_iff Z zfc e inj full).mpr peak,fun s hs => ?_⟩
  obtain ⟨u,hu,rfl⟩ := (full p s).mp hs
  exact (guide u hu).imp (subset_iff e inj full).mpr (subset_iff e inj full).mpr
end

end GroupwiseTrees
end InfinitaryCombinatorics.CountableSupport
