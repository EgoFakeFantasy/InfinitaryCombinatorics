import Formalizations.UniversalNull.DiagonalLimit

/-! Inverse limits and transport of open sets and clopens. A finite
modulus of either old map is still a modulus of its extension. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

variable {Q f' g' : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Twin_d / twin_m (w P f g) in M using K₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,P,P) ∧
    Formula.satisfies_isFunctionFromTo_iff(g,P,P) ∧
    (∀ x y, entry_sat_l(x,y,f) ↔ entry_sat_l(y,x,g)) ∧
    uniform_sat_l(w,f) ∧ uniform_sat_l(w,g)⟫

theoremₛ swap_twin (a : Twin_d pairs w P f g) : Twin_d pairs w P g f :=
  ⟨a.2.1,a.1,fun x y => (a.2.2.1 y x).symm,a.2.2.2.2,a.2.2.2.1⟩

theoremₛ extend_twin (hw : M.IsOmega w) (power : pow P w) (dense : DenseReals_d M w P Q)
    (a : Twin_d pairs w Q f g) :
    ∃ f' g', Twin_d pairs w P f' g' ∧ Extends_d M w P f f' ∧ Extends_d M w P g g' := by
  obtain_dep ⟨f',fn,ef,uf⟩ := extend_map Z hw power dense a.1 a.2.2.2.1
  obtain_dep ⟨g',gn,eg,ug⟩ := extend_map Z hw power dense a.2.1 a.2.2.2.2
  refine ⟨f',g',⟨fn,gn,?_,uf,ug⟩,ef,eg⟩
  intro x y
  rw [ef x y,eg y x]
  constructor
  · rintro ⟨hx,hy,h⟩
    refine ⟨hy,hx,?_⟩
    intro m hm n hn
    obtain_dep ⟨u,v,uv,xu,yv⟩ := h n hn m hm
    exact ⟨v,u,(a.2.2.1 u v).mp uv,yv,xu⟩
  rintro ⟨hy,hx,h⟩
  refine ⟨hx,hy,?_⟩
  intro m hm n hn
  obtain_dep ⟨v,u,vu,yv,xu⟩ := h n hn m hm
  exact ⟨u,v,(a.2.2.1 u v).mpr vu,xu,yv⟩

theoremₛ extends_entry (dense : DenseReals_d M w P Q) (fn : M.IsSetFunctionFromTo pairs f Q Q)
    (ext : Extends_d M w P f f') (xy : ent x y f) : ent x y f' :=
  (ext x y).mpr ⟨dense.1 _ (fn.input_mem_of_pairMember xy),dense.1 _ (fn.output_mem_of_pairMember xy),
    fun _ _ _ _ => ⟨x,y,xy,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩⟩

theoremₛ read_pre (fn : M.IsSetFunctionFromTo pairs f P P) (pre : Pre_d M P f X Y)
    (xy : ent x y f) : M.mem x Y ↔ M.mem y X := by
  refine ⟨?_,fun hy => (pre x).mpr ⟨fn.input_mem_of_pairMember xy,y,hy,xy⟩⟩
  intro hx
  obtain_dep ⟨_,u,hu,xu⟩ := (pre x).mp hx
  exact (fn.1.2 x u y xu xy) ▸ hu

theoremₛ twin_pre (a : Twin_d pairs w P f g) (sub : M.MemberSubset X P)
    (pre : Pre_d M P f X Y) : Pre_d M P g Y X := by
  intro x
  constructor
  · intro hx
    obtain_dep ⟨y,_,xy⟩ := a.2.1.2.2 x (sub x hx)
    exact ⟨sub x hx,y,(read_pre Z a.1 pre ((a.2.2.1 y x).mpr xy)).mpr hx,xy⟩
  rintro ⟨_,y,hy,xy⟩
  exact (read_pre Z a.1 pre ((a.2.2.1 y x).mpr xy)).mp hy

theoremₛ pre_inside (fn : M.IsSetFunctionFromTo pairs f P P) (pre : Pre_d M P f X Y)
    (xy : ent x y f) (atY : Inside_d M P X n y) (mod : Modulus_d M f m n) :
    Inside_d M P Y m x := by
  intro u hu xu
  obtain_dep ⟨v,hv,uv⟩ := fn.2.2 u hu
  exact (read_pre Z fn pre uv).mpr (atY v hv (mod x y u v xy uv xu))

theoremₛ pre_open (fn : M.IsSetFunctionFromTo pairs f P P) (unif : Uniform_d M w f)
    (op : CantorMass.Open_d M w P X) (pre : Pre_d M P f X Y) : CantorMass.Open_d M w P Y := by
  refine ⟨fun _ h => ((pre _).mp h).1,?_⟩
  intro x hx
  obtain_dep ⟨_,y,hy,xy⟩ := (pre x).mp hx
  obtain_dep ⟨n,hn,dec⟩ := op.2 y hy
  obtain_dep ⟨m,hm,mod⟩ := unif n hn
  exact ⟨m,hm,pre_inside Z fn pre xy dec mod⟩

theoremₛ pre_clopen (fn : M.IsSetFunctionFromTo pairs f P P) (unif : Uniform_d M w f)
    (cl : Clopen_d M w P X) (pre : Pre_d M P f X Y) : Clopen_d M w P Y := by
  obtain_dep ⟨_,n,hn,dec⟩ := cl
  obtain_dep ⟨m,hm,mod⟩ := unif n hn
  refine ⟨fun _ h => ((pre _).mp h).1,m,hm,?_⟩
  intro x hx
  obtain_dep ⟨_,y,hy,xy⟩ := (pre x).mp hx
  exact pre_inside Z fn pre xy (dec y hy) mod

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
