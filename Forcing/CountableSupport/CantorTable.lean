import CantorAtlas
import SlalomTests

/-! Turning ground slaloms into thin tables with a fixed ambient product. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

theorem block_of_sub (hw : M.IsOmega w) (blocks : Mad.Blocks.Space pairs w D)
    (hm : M.mem m w) (tm : M.MemberSubset t m) : M.mem t D :=
  (blocks t).mpr ⟨fun i hi => (hw.isOrdinal kp).transitive m hm i (tm i hi),m,hm,inc Z tm⟩

/-- The code tests every constraint of length m. A length can occur
many times and the test can be vacuous at other lengths. -/
theoremₛ table (hw : M.IsOmega w) (blocks : Mad.Blocks.Space pairs w D) (rect : prod W w D)
    (f E s : M.Domain) : ∃ R, M.MemberSubset R W ∧
      ∀ m t, ent m t R ↔ M.mem m w ∧ M.MemberSubset t m ∧
        ∀ i, ent i m f → ∀ a, ent t a E → ent i a s := by
  obtainₛ R,cut := ⟪p ∈ W | ∃ m t, kpair_sat_l(p,m,t) ∧ m ∈ w ∧ t ⊆ m ∧
    ∀ i, entry_sat_l(i,m,f) → ∀ a, entry_sat_l(t,a,E) → entry_sat_l(i,a,s)⟫
  refine ⟨R,fun p h => ((cut p).mp h).1,fun m t => ⟨?_,?_⟩⟩
  · rintro ⟨p,mt,hp⟩
    obtain_dep ⟨n,u,nu,h⟩ := ((cut p).mp hp).2
    obtain ⟨rfl,rfl⟩ := pairs.injective mt nu
    exact h
  intro h
  obtain_dep ⟨p,mt⟩ := pairs.total m t
  exact ⟨p,mt,(cut p).mpr ⟨(rect p).mpr
    ⟨m,h.1,t,block_of_sub Z hw blocks h.1 h.2.1,mt⟩,m,t,mt,h⟩⟩

/-- At length f(i) the row of the table injects into the range of
the slalom's i-th list. The allowance pays for that entire list. -/
theoremₛ thin_table (hw : M.IsOmega w) (blocks : Mad.Blocks.Space pairs w D)
    (names : M.IsSetInjectionFromTo pairs E D w)
    (ff : M.IsSetFunctionFromTo pairs f w w) (pay : ∀ i m, ent i m f → Allows_d pairs h i m)
    (fh : M.IsSetFunctionFromTo pairs h w w) (fa : M.IsSetFunctionFromTo pairs a w w)
    (fit : Narrow.Fits_d pairs w a h s)
    (read : ∀ m t, ent m t R ↔ M.mem m w ∧ M.MemberSubset t m ∧
      ∀ i, ent i m f → ∀ b, ent t b E → ent i b s) : Thin_d pairs w R := by
  intro i hi
  obtain_dep ⟨m,hm,im⟩ := ff.2.2 i hi
  obtain_dep ⟨j,k,V,H,U,sj,ik,v,rect,u,size⟩ := pay i m im
  obtain_dep ⟨b,_,ib⟩ := fa.2.2 i hi
  obtain_dep ⟨l,fl,slot⟩ := fit.2 i k b ik ib
  obtainₛ I,ran := ⟪ranₛ(l)⟫
  have count := small_range Z ((hw.isOrdinal kp).mem (fh.output_mem_of_pairMember ik))
    (refl Z k) fl.1 fl.2.1 ran
  obtainₛ A,cut := ⟪t ∈ D | entry_sat_l(m,t,R)⟫
  obtainₛ g,fn,law := ⟪t ∈ A ↦ y ∈ I | entry_sat_l(t,y,E)⟫ using pairs
  case total =>
    intro t ht
    obtain_dep ⟨y,_,ty⟩ := names.1.2.2 t ((cut t).mp ht).1
    exact ⟨y,ty⟩
  case unique => exact fun t _ => names.1.1.2 t
  case bound =>
    intro t y ht ty
    exact (ran y).mpr (slot y (((read m t).mp ((cut t).mp ht).2).2.2 i im y ty))
  have ak : card A k := trans Z ⟨g,fn,fun t r y p q => names.2 t r y
    ((law t y).mp p).2 ((law r y).mp q).2⟩ count
  obtainₛ B,d := ⟪𝒫(i)⟫
  have bv : card B V := inc Z (fun t ht => (v t).mpr (fun z hz =>
    (sj z).mpr (.inl (((d t).mp ht) z hz))))
  obtainₛ L,ba := ⟪B × A⟫ using pairs
  obtainₛ J,ab := ⟪A × B⟫ using pairs
  refine ⟨m,hm,B,U,A,d,u,⟨L,ba,trans Z (swap Z ba ab)
    (trans Z (product Z ab rect ak bv) size)⟩,?_⟩
  intro t mt
  exact (cut t).mpr ⟨block_of_sub Z hw blocks hm ((read m t).mp mt).2.1,mt⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
