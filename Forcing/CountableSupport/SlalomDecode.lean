import SlalomPacking
import SlalomCodes

/-! From a bounded list of possible row codes back to a slalom over the original alphabets. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Narrow
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)
private set_predicate Decode_d / decode_m (E a u v i x) in M using I :=
  ⟪∃ k m y t l, entry_sat_l(i,k,u) ∧ entry_sat_l(i,m,a) ∧ entry_sat_l(i,y,v) ∧
    entry_sat_l(t,y,E) ∧ Formula.satisfies_isFunctionFromTo_iff(t,k,m) ∧ entry_sat_l(l,x,t)⟫

private set_predicate Pick_d / pick_m (E T k m j t) in M using I :=
  ⟪∀ y b, entry_sat_l(j,y,T) → entry_sat_l(b,y,E) →
    Formula.satisfies_isFunctionFromTo_iff(b,k,m) → Formula.satisfies_extensionalEq_iff_eq(b,t)⟫
end

private theoremₛ pick (code : WidthCoding.Codes pairs w E) (fn : M.IsSetFunction pairs T)
    (pos : ∃ x, M.mem x m) (k j : M.Domain) :
    ∃ t, M.IsSetFunctionFromTo pairs t k m ∧ Pick_d pairs E T k m j t := by
  by_cases used : ∃ y b, Entry_d M j y T ∧ Entry_d M b y E ∧ M.IsSetFunctionFromTo pairs b k m
  · obtain_dep ⟨y,b,jy,by',fb⟩ := used
    obtain_dep ⟨_,_,inj⟩ := code
    refine ⟨b,fb,fun d c jd cd _ => ?_⟩
    exact inj.2 c b y (fn.2 j d y jd jy ▸ cd) by'
  obtain_dep ⟨x,hx⟩ := pos
  obtain_dep ⟨t,ft,_⟩ := ZF.exists_constantFunction zf pairs (source := k) hx
  exact ⟨t,ft,fun y b jy by' fb => (used ⟨y,b,jy,by',fb⟩).elim⟩

/-- A predictor v for the real coding the rows of a narrow slalom
can be decoded uniformly in the ground. Invalid codes are ignored. -/
theoremₛ decode (hw : M.IsOmega w) (code : WidthCoding.Codes pairs w E)
    (pos : Positive_d pairs w a) (fb : Positive_d pairs w b)
    (width : Budget_d pairs w u) (room : Room pairs u h) (small : Fits_d pairs w b u v) :
    ∃ z, Fits_d pairs w a h z ∧ ∀ i k m y t l x,
      Entry_d M i k u → Entry_d M i m a → Entry_d M i y v → Entry_d M t y E →
      M.IsSetFunctionFromTo pairs t k m → Entry_d M l x t → Entry_d M i x z := by
  obtainₛ z,graph,edge := ⟪i,x ∈ w | decode_sat_l(E,a,u,v,i,x)⟫ using pairs
  refine ⟨z,⟨graph,?_⟩,?_⟩
  · intro i r m ir im
    have hi := pos.1.input_mem_of_pairMember im
    obtain_dep ⟨k,_,ik⟩ := width.1.1.2.2 i hi
    obtain_dep ⟨d,_,id⟩ := fb.1.2.2 i hi
    obtain_dep ⟨T,fT,contains⟩ := small.2 i k d ik id
    let ρ := ((((Definable.nilEnv w).push E).push T).push k).push m
    let φ : BinarySchema 4 := {
      code := closedₛ pick_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have rel j t : φ.denote ρ j t ↔ Pick_d pairs E T k m j t :=
      readₛ pick_sat_l pairs Z.1 ((ρ.push j).push t)
        (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    apply pack Z (pos.2 i m im) (room i k r ik ir) φ ρ
    · intro j _
      obtain_dep ⟨t,ft,sel⟩ := pick Z code fT.1 (pos.2 i m im) k j
      exact ⟨t,ft,(rel j t).mpr sel⟩
    intro x ix
    obtain_dep ⟨p,q,y,t,l,ip,iq,iy,ty,ft,lx⟩ := ((edge i x).mp ix).2.2
    obtain_dep ⟨j,jy⟩ := contains y iy
    have eq := width.1.1.1.2 i k p ik ip
    have same := pos.1.1.2 i m q im iq
    subst p
    subst q
    exact ⟨j,fT.input_mem_of_pairMember jy,fun b law =>
      ⟨l,(rel j b).mp law y t jy ty ft ▸ lx⟩⟩
  intro i k m y t l x ik im iy ty ft lx
  have xm := ft.output_mem_of_pairMember lx
  exact (edge i x).mpr ⟨pos.1.input_mem_of_pairMember im,
    (hw.isOrdinal kp).transitive m (pos.1.output_mem_of_pairMember im) x xm,
    k,m,y,t,l,ik,im,iy,ty,ft,lx⟩

end Narrow

end InfinitaryCombinatorics.CountableSupport
