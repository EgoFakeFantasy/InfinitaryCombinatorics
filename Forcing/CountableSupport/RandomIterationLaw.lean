import RandomCone

/-! Preservation of positive outer measure by Miller and Laver countable support iterations. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
variable {π : M.Domain}

variable (φ : UnarySchema 2)

/-- Every old set of positive outer measure still has positive
outer measure, with null covers quantified in the extension. -/
noncomputable def keepsPositive : Sentence :=
  CheckedLaw.atStages φ RandomPreservation.schema true

theoremₛ preserves_positive (proof : Derives ZFC (keepsPositive φ))
    (hw : M.IsOmega w) (pos : Positive_d pairs w X)
    (it : Row_iteration_d pairs true w b (successor (Definable.nameSchema φ))
      (Definable.nilEnv w) δ F G)
    (hd : ent γ D F) (hv : ent γ V G) (gen : Generic_d M D V D Ω) :
    Miller.CheckedAt Z RandomPreservation.Positive w X b D V Ω :=
  CheckedLaw.preserves_support Z φ RandomPreservation.schema true RandomPreservation.Positive
    RandomPreservation.read proof hw pos it hd hv gen

/-- At the empty row every function test is checked. No interval or
external standardness of the natural numbers is needed. -/
theoremₛ empty_positive (hw : M.IsOmega w) (alpha : Alphabet_d pairs w E)
    (part : Partition_d pairs w J) (empty : ∀ i, ¬ M.mem i b)
    (row : Row_stage_d M b B R b) (pos : Positive_d pairs w X)
    (gen : Generic_d M B R B Ω) :
    Miller.CheckedAt Z RandomPreservation.Positive w X b B R Ω := by
  have eq := trivial Z empty row gen
  subst Ω
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf gen (show b = b from rfl)
  have ez := preserves_zfc_l row.order Z gen
  have nat := ext_omega Z row gen ez e all inj hw
  obtain_dep ⟨P,py,sub,large⟩ := pos
  obtain_dep ⟨Q,pq⟩ := ZF.exists_powerSet (ZFC.models_zf_l ez) (e w)
  refine ⟨ez,e,chk,Q,pq,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (all X y).mp hy
    exact (pq _).mpr ((subset_iff e inj all).mpr ((py x).mp (sub x hx)))
  intro small
  obtain_dep ⟨f,fn,hit⟩ := code_null ez nat pq (image_alphabet Z ez e inj all hw nat alpha)
    (image_partition Z ez e inj all part) small
  obtain ⟨g,rfl⟩ := trivial_check_onto_l row.order zf gen e chk all f
  apply large
  apply (tests_iff Z hw py alpha part sub).mpr
  exact ⟨g,reflect_func Z ez e inj all fn,fun x hx =>
    (recurs_iff Z ez e inj all hw nat alpha).mp (hit _ ((image_member_l e inj all).mpr hx))⟩

/-- Properness supplies the internal lift. The factor game supplies
the extra preservation used at the successors of the induction. -/
theoremₛ derives_positive (spec : Definable.Ordered.{0} φ)
    (proper : Definable.IsProper.{0} φ) (factor : Factor.{0} φ) :
    Derives ZFC (keepsPositive φ) := by
  apply CheckedLaw.derives_support _ _ _ RandomPreservation.Positive RandomPreservation.read
  intro N C enum onto w X b δ F K i D V G hw pos it hd hv gen
  obtain ⟨rule,pr⟩ := rules C hw (Definable.factor C φ proper (Definable.nilEnv w))
  obtain_dep ⟨E,alpha⟩ := alphabet C hw
  obtain_dep ⟨J,part⟩ := partition C hw
  have fin := it.1.stages i D V hd hv
  by_cases bg : N.mem b i
  · obtain_dep ⟨p,gp⟩ := gen.inhabited
    have gb := gen.upward p b gp fin.base (fin.top p (gen.proper p gp).1)
    obtain_dep ⟨e,chk,all,inj⟩ := check_map_l fin.order (ZFC.models_zf_l C) gen gb
    have ez := preserves_zfc_l fin.order C gen
    exact ⟨ez,e,chk,positive_of_avoidance C hw alpha part pos
      (dense C enum onto spec factor hw alpha part rule pr it hd hv bg pos) fin.order gen gb ez e chk all inj⟩
  have ord := it.1.conditions.1.mem ((it.1.conditions.2.2 i).mpr ⟨D,hd⟩)
  have eq := C.1.eq_of_same_members i b fun a => iff_of_false
    (fun h => bg (ord.empty_mem_of_nonempty (ZF.modelsKP (ZFC.models_zf_l C)) ⟨a,h⟩ it.1.empty))
    (it.1.empty a)
  subst i
  exact empty_positive C hw alpha part it.1.empty fin pos gen

theoremₛ derives_miller : Derives ZFC (keepsPositive Miller.formula) :=
  derives_positive _ Miller.ordered Miller.presentation.projections miller_factor

theoremₛ derives_laver : Derives ZFC (keepsPositive Laver.formula) :=
  derives_positive _ Laver.ordered Laver.presentation.projections laver_factor

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
