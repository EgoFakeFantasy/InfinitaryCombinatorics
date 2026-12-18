import CategoryMinima

/-! Nowhere dense boxes with monotone coordinate bounds. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

section
variable (M : Structure.{u})

/-- A digit is either zero or strictly below some f(j) with j ≤ i.
Keeping zero available makes the box nonempty even for the zero map. -/
set_predicate Allowed_d / allowed_m (f i a) in M :=
  ⟪(∀ x, ¬ x ∈ a) ∨ ∃ j b, (j ∈ i ∨ Formula.satisfies_extensionalEq_iff_eq(j,i)) ∧
    entry_sat_l(j,b,f) ∧ a ∈ b⟫

set_predicate Inside_d / inside_m (f t) in M :=
  ⟪∀ i a, entry_sat_l(i,a,t) → Allowed_d(f,i,a)⟫

set_predicate Box_d / box_m (N f X) in M :=
  ⟪∀ x, x ∈ X ↔ x ∈ N ∧ Inside_d(f,x)⟫
end

theoremₛ box_thin (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (ff : M.IsSetFunctionFromTo pairs f w w) (box : Box_d M N f X) : Nowhere_d M S X := by
  intro s hs
  obtain_dep ⟨n,hn,fs⟩ := (space s).mp hs
  obtain_dep ⟨b,hb,bound⟩ := ZF.omega_prefix_bound_l zf hw ff hn
  obtain_dep ⟨m,sm,hm⟩ := hw.1.2 n hn
  obtain_dep ⟨a,sa,ha⟩ := hw.1.2 b hb
  obtain_dep ⟨t,ft,st,after⟩ := pad Z fs (m := m) (fun i hi => (sm i).mpr (.inl hi)) ha
  have na := after n sm.predecessor_mem (KP.mem_irrefl_d kp n)
  refine ⟨t,(space t).mpr ⟨m,hm,ft⟩,st,fun x hx tx => ?_⟩
  rcases ((box x).mp hx).2 n a (entry_le tx na) with empty | ⟨i,y,le,iy,ay⟩
  · exact empty b sa.predecessor_mem
  have ord := (hw.isOrdinal kp).mem ha
  exact KP.mem_irrefl_d kp a (ord.transitive y
    (ord.transitive b sa.predecessor_mem y (bound i y le iy)) a ay)

include Z in
theoremₛ nowhere_meager (hw : M.IsOmega w) (thin : Nowhere_d M S X) : Meager_d M w S X := by
  obtainₛ W,prod := ⟪w × S⟫ using pairs
  obtainₛ R,mem := ⟪v ∈ W | ∃ i t, kpair_sat_l(v,i,t) ∧ ∀ x ∈ X, ¬ (t ⊆ x)⟫
  refine ⟨R,?_,?_⟩
  · intro i hi s hs
    obtain_dep ⟨t,ht,st,away⟩ := thin s hs
    obtain_dep ⟨v,vt⟩ := (pairs).total i t
    exact ⟨t,ht,st,v,vt,(mem v).mpr ⟨(prod v).mpr ⟨i,hi,t,ht,vt⟩,i,t,vt,away⟩⟩
  intro x hx meet
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨t,_,⟨v,vt,hv⟩,tx⟩ := meet o ho
  obtain_dep ⟨_,j,s,vs,away⟩ := (mem v).mp hv
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M vt vs
  exact away x hx tx

theoremₛ box_member (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (ff : M.IsSetFunctionFromTo pairs f w w) (box : Box_d M N f X) : Member_d M w S N X :=
  ⟨fun x hx => ((box x).mp hx).1,nowhere_meager Z hw (box_thin Z hw space ff box)⟩

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
