import SlalomDecode
import SlalomImage

/-! The bounded-code argument for composition of the Laver property. No restriction is imposed on the new slalom beyond its finite row bounds. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Narrow
variable {w θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Send_d / send_m (a u E s i y) in M using I :=
  ⟪∃ k m t, entry_sat_l(i,k,u) ∧ entry_sat_l(i,m,a) ∧ entry_sat_l(t,y,E) ∧
    lists_sat_l(i,s,k,m,t)⟫

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate SendBelow_d / sendBelow_m (a u E s b i y) in M using I :=
  ⟪send_sat_l(a,u,E,s,i,y) ∧ ∀ d, entry_sat_l(i,d,b) → y ∈ d⟫

/-- Choose a code independently at each coordinate in the new model.
The bound b and the finite word dictionary can come from the old one. -/
theoremₛ encode (hw : M.IsOmega w) (fa : Positive_d pairs w a)
    (fu : Positive_d pairs w u) (fb : Positive_d pairs w b)
    (cap : ∀ i d, Entry_d M i d b → Bound_d pairs a u E i d)
    (fit : Fits_d pairs w a u s) :
    ∃ f, M.IsSetFunctionFromTo pairs f w w ∧ Bounding.Lt_d M f b ∧
      ∀ i y, Entry_d M i y f → Send_d pairs a u E s i y := by

  let ρ := (((((Definable.nilEnv w).push a).push u).push E).push s).push b
  let φ : BinarySchema 5 := {
    code := closedₛ sendBelow_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i y : φ.denote ρ i y ↔ SendBelow_d pairs a u E s b i y :=
    readₛ sendBelow_sat_l pairs Z.1 ((ρ.push i).push y)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨k,_,ik⟩ := fu.1.2.2 i hi
    obtain_dep ⟨m,_,im⟩ := fa.1.2.2 i hi
    obtain_dep ⟨d,hd,id⟩ := fb.1.2.2 i hi
    obtain_dep ⟨t,ft,listed⟩ := fit.2 i k m ik im
    obtain_dep ⟨y,yd,ty⟩ := (cap i d id).2 k m ik im t ft
    exact ⟨y,(hw.isOrdinal kp).transitive d hd y yd,(rel i y).mpr
      ⟨⟨k,m,t,ik,im,ty,ft,listed⟩,fun b ib => fb.1.1.2 i d b id ib ▸ yd⟩⟩)
  exact ⟨f,fn,fun i y d iy id => ((rel i y).mp (law i y iy)).2 d id,
    fun i y iy => ((rel i y).mp (law i y iy)).1⟩

section
variable {N : Structure.{u}} (C : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (all : ∀ a y, N.mem y (e a) ↔ ∃ t, M.mem t a ∧ e t = y)
include Z C inj all

/-- If old slaloms capture all new bounded reals, an old slalom
also absorbs each new, sufficiently narrow slalom pointwise. -/
theorem absorb (hw : M.IsOmega w) (nat : N.IsOmega (e w)) (family : Tests_d pairs w X)
    (prev : Captured_d (pairing C) (e w) (e X))
    (pos : Positive_d pairs w a) (width : Budget_d pairs w u) (room : Room pairs u h)
    {S : N.Domain} (fit : Fits_d (pairing C) (e w) (e a) (e u) S) :
    ∃ z, Fits_d pairs w a h z ∧ N.MemberSubset S (e z) := by
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj all
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) C.1
  obtain_dep ⟨E,code⟩ := WidthCoding.codes Z hw
  obtain_dep ⟨b,fb,cap⟩ := bounds Z hw code pos width.1
  obtain_dep ⟨Y,sp⟩ := space Z w b u
  have test := (family b Y).mpr ⟨fb,u,width,sp⟩
  have bound i d (id : Entry_d N i d (e b)) : Bound_d (pairing C) (e a) (e u) (e E) i d := by
    obtain_dep ⟨p,q,pq,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj all id
    exact image_bound Z C e inj all hw nat width.1 (cap p q pq)
  obtain_dep ⟨f,fn,lt,send⟩ := encode C nat (image_positive Z C e inj all pos)
    (image_positive Z C e inj all width.1) (image_positive Z C e inj all fb) bound fit
  obtain_dep ⟨V,hV,caught⟩ := prev _ _ ((edge _ _ _).mp test) f fn lt
  obtain ⟨v,hv,rfl⟩ := (all Y V).mp hV
  obtain_dep ⟨z,hz,read⟩ := decode Z hw code pos fb width room ((sp v).mp hv)
  refine ⟨z,hz,?_⟩
  intro p hp
  obtain_dep ⟨I,x,ix⟩ := fit.1.1 p hp
  have hit : Entry_d N I x S := ⟨p,ix,hp⟩
  obtain ⟨i,hi,rfl⟩ := (all w I).mp (fit.1.2 _ _ hit).1
  obtain_dep ⟨y,hy,iy⟩ := fn.2.2 _ (mem.mpr hi)
  obtain_dep ⟨K,L,T,iK,iL,Ty,fT,listed⟩ := send _ _ iy
  obtain_dep ⟨l,lx⟩ := listed x hit
  have iv : Entry_d N (e i) y (e v) := iy.elim fun q h => ⟨q,h.1,caught q h.2⟩
  obtain_dep ⟨a₀,k,ak,ai,rfl⟩ := image_entry_pull_l kp C.1 e inj all iK
  obtain_dep ⟨a₁,m,am,bi,rfl⟩ := image_entry_pull_l kp C.1 e inj all iL
  obtain_dep ⟨t,d,td,rfl,rfl⟩ := image_entry_pull_l kp C.1 e inj all Ty
  obtain_dep ⟨j,c,jc,_,rfl⟩ := image_entry_pull_l kp C.1 e inj all lx
  have hk := width.1.1.output_mem_of_pairMember ak
  obtain_dep ⟨n,s,_,fs,nk,st⟩ :=
    image_finite_function_pull_l zf (ZFC.models_zf_l C) e inj all hw nat (mem.mpr hk) fT
  have iz := read i k m d t j c (inj ai ▸ ak) (inj bi ▸ am) ((edge _ _ _).mpr iv) td
    (inj nk ▸ inj st ▸ fs) jc
  obtain_dep ⟨q,qix,hq⟩ := (edge _ _ _).mp iz
  exact kpair_unique_l N C.1 qix ix ▸ hq
end

end Narrow

end InfinitaryCombinatorics.CountableSupport
