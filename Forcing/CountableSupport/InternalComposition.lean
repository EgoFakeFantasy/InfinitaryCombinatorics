import InternalTukey

/-! Composition of Galois–Tukey connections on internal graphs. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace InternalRelation

/-- Compose on the preimage of the actual domain of the second
graph. The ambient domains of the two maps need not match. -/
theoremₛ Maps.compose {P Q R : M.Domain → Prop} {f g : M.Domain}
    (first : Maps pairs P Q f) (second : Maps pairs Q R g) :
    ∃ h, Maps pairs P R h ∧ ∀ x z, P x → Entry_d M x z h →
      ∃ y, Q y ∧ Entry_d M x y f ∧ Entry_d M y z g := by
  obtain_dep ⟨⟨A,B,ff⟩,a⟩ := first
  obtain_dep ⟨⟨C,D,fg⟩,b⟩ := second
  obtainₛ X,cut := ⟪x ∈ A | ∃ y ∈ C, entry_sat_l(x,y,f)⟫
  obtain_dep ⟨r,rest⟩ := ZF.exists_restriction zf pairs f X
  have fr : M.IsSetFunctionFromTo pairs r X C := by
    have res := rest.isSetFunctionFromTo ff (fun x hx => ((cut x).mp hx).1)
    refine ⟨res.1,res.2.1,?_⟩
    intro x hx
    obtain_dep ⟨_,y,hy,xy⟩ := (cut x).mp hx
    exact ⟨y,hy,(rest.2 x y).mpr ⟨hx,xy⟩⟩
  obtain_dep ⟨h,fh,read⟩ := ZF.exists_compositionFunction zf pairs fr fg
  refine ⟨h,⟨⟨X,D,fh⟩,?_⟩,?_⟩
  · intro x hx
    obtain_dep ⟨y,hy,xy⟩ := a x hx
    obtain_dep ⟨z,hz,yz⟩ := b y hy
    have xm := (cut x).mpr ⟨ff.input_mem_of_pairMember xy,y,fg.input_mem_of_pairMember yz,xy⟩
    exact ⟨z,hz,(read x z).mpr ⟨xm,y,(rest.2 x y).mpr ⟨xm,xy⟩,yz⟩⟩
  intro x z hx xz
  obtain_dep ⟨_,y,xr,yz⟩ := (read x z).mp xz
  have xy := ((rest.2 x y).mp xr).2
  obtain_dep ⟨v,hv,xv⟩ := a x hx
  exact ⟨y,ff.1.2 x v y xv xy ▸ hv,xy,yz⟩

theoremₛ Reduces.trans {S T U : InternalRelation M}
    (a : S.Reduces T pairs) (b : T.Reduces U pairs) : S.Reduces U pairs := by
  obtain_dep ⟨_,_,f,g,st⟩ := a
  obtain_dep ⟨_,_,p,q,tu⟩ := b
  obtain_dep ⟨F,ff,left⟩ := f.compose Z p
  obtain_dep ⟨G,gg,right⟩ := q.compose Z g
  refine ⟨F,G,ff,gg,?_⟩
  intro x u y v hx hy xu yv h
  obtain_dep ⟨z,hz,xz,zu⟩ := left x u hx xu
  obtain_dep ⟨t,ht,yt,tv⟩ := right y v hy yv
  exact st x z t v hx ht xz tv (tu z u y t hz hy zu yt h)

end InternalRelation

end InfinitaryCombinatorics.CountableSupport
