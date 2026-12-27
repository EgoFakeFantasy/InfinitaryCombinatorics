import Formalizations.MeetingMADNegativeInner.FiniteIncreasingEnumeration
import Formalizations.MeetingMADNegativeInner.NativeTreePoison
import Formalizations.MeetingMADNegativeGlobal.NativePoisonTransport

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open Formalizations.MeetingMADNegativeGlobal

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

theorem native_image_poison_hit {N : Structure.{u}} (nz : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {w k Q B a i : M.Domain}
    (hw : N.IsOmega (e w)) (hk : M.mem k w) (Qw : M.MemberSubset Q w)
    (hit : IndexedPoisonHit_d pairs k Q B a i)
    {F f : N.Domain} (bij : N.IsSetBijectionFromTo (pairing nz) f (e k) (e Q))
    (inc : ∀ j l x y, N.mem j l → Entry_d N j x f → Entry_d N l y f → N.mem x y)
    (grid : ∀ j x p, KPair_d N p (e i) j → (Entry_d N j x f ↔ Entry_d N p x F)) :
    AboveActorHit_d N F (e a) (e i) (e B) := by
  obtain_dep ⟨f₀,enum,j,jB,x,xa,ix,jx⟩ := hit
  have mem {x y : M.Domain} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) nz.1
  have fbij : N.IsSetBijectionFromTo (pairing nz) (e f₀) (e k) (e Q) := by
    refine ⟨image_injection_l e inj full enum.1.1,?_⟩
    intro y hy
    obtain ⟨y₀,hy₀,rfl⟩ := (full Q y).mp hy
    obtain_dep ⟨u,hu,uy⟩ := enum.1.2 y₀ hy₀
    exact ⟨e u,mem.mpr hu,(edge u y₀ f₀).mp uy⟩
  have finc : ∀ j l x y, N.mem j l → Entry_d N j x (e f₀) →
      Entry_d N l y (e f₀) → N.mem x y := by
    intro j l x y jl jx ly
    obtain ⟨j₀,jk,rfl⟩ := (full k j).mp (fbij.1.1.input_mem_of_pairMember jx)
    obtain ⟨l₀,lk,rfl⟩ := (full k l).mp (fbij.1.1.input_mem_of_pairMember ly)
    obtain ⟨x₀,xq,rfl⟩ := (full Q x).mp (fbij.1.1.output_mem_of_pairMember jx)
    obtain ⟨y₀,yq,rfl⟩ := (full Q y).mp (fbij.1.1.output_mem_of_pairMember ly)
    exact mem.mpr (enum.2 j₀ l₀ x₀ y₀ (mem.mp jl) ((edge j₀ x₀ f₀).mpr jx)
      ((edge l₀ y₀ f₀).mpr ly))
  have eq := finite_increasing_bijection_unique nz hw (mem.mpr hk)
    ((subset_iff e inj full).mpr Qw) fbij bij finc inc
  obtain_dep ⟨p,pair⟩ := (pairing nz).total (e i) (e j)
  exact ⟨e j,mem.mpr jB,p,e x,pair,(grid (e j) (e x) p pair).mp
    (eq ▸ (edge j x f₀).mp jx),mem.mpr xa,mem.mpr ix⟩

#print axioms native_image_poison_hit
end Formalizations.MeetingMADNegativeInner
