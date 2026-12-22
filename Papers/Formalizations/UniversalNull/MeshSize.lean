import Formalizations.UniversalNull.FiniteState
import YesMetaZFC.SetTheory.Card.Arithmetic.Addition
import YesMetaZFC.SetTheory.Card.Arithmetic.Multiplication
import Mathlib.Algebra.Order.Ring.Defs

/-! Interpret the mesh indices and the sizes of the trials by the *internal*
finite cardinals of the model. The comparison lemmas work even when its
natural numbers are not externally well founded. -/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} {Z : M.Models ZFC}
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}

variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {hw : M.IsOmega w}


structure Mesh (Z : M.Models ZFC) (hw : M.IsOmega w) where
  val : M.Domain
  mem : M.mem val w

namespace Mesh

@[ext] theorem ext {a b : Mesh Z hw} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem cardinal (a : Mesh Z hw) : M.IsCardinal pairs a.val := by
  refine ⟨(hw.isOrdinal kp).mem a.mem,?_⟩
  intro i hi e
  obtain ⟨f,hf⟩ := e.symm zf pairs
  exact ZF.finite_ordinal_not_le_l pairs zf hw a.val a.mem i hi ⟨f,hf.1⟩

theorem self (a : Mesh Z hw) : M.IsCardinalOf pairs a.val a.val :=
  ⟨a.cardinal,Structure.Equinumerous.refl zf pairs a.val⟩

theorem small (a : Mesh Z hw) : Finite_d pairs w a.val := ⟨a.val,a.mem,CantorMass.refl Z _⟩

def size (Z : M.Models ZFC) (hw : M.IsOmega w) (fa : Finite_d pairs w A) : Mesh Z hw :=
  ⟨(finite_size Z hw fa).choose,(finite_size Z hw fa).choose_spec.1⟩

theorem size_spec (fa : Finite_d pairs w A) : M.IsCardinalOf pairs (size Z hw fa).val A :=
  ⟨cardinal _,(finite_size Z hw fa).choose_spec.2⟩

theorem size_eq (fa : Finite_d pairs w A) {a : Mesh Z hw} (e : M.Equinumerous pairs a.val A) :
    size Z hw fa = a :=
  ext (((size_spec (Z := Z) (hw := hw) fa).1).eq_of_equinumerous zf pairs a.cardinal
    ((size_spec (Z := Z) (hw := hw) fa).2.trans zf pairs (e.symm zf pairs)))

theorem size_self (a : Mesh Z hw) : size Z hw a.small = a := size_eq _ a.self.2

theorem le_iff_mem_eq (a b : Mesh Z hw) :
    card a.val b.val ↔ M.mem a.val b.val ∨ a = b := by
  constructor
  · intro h
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 a.mem b.mem with e | l | g
    · exact .inr (ext e)
    · exact .inl l
    exact (ZF.finite_ordinal_not_le_l pairs zf hw _ a.mem _ g h).elim
  rintro (h|rfl)
  · exact inc Z (b.cardinal.1.transitive.memberSubset h)
  exact CantorMass.refl Z _

instance : LinearOrder (Mesh Z hw) where
  le a b := card a.val b.val
  le_refl _ := CantorMass.refl Z _
  le_trans _ _ _ := CantorMass.trans Z
  le_antisymm a b ab ba := ext (a.cardinal.eq_of_equinumerous zf pairs b.cardinal
    (ZF.equinumerous_of_cardinalLessOrEqual zf pairs ab ba))
  le_total a b := CantorMass.total Z _ _
  toDecidableLE := Classical.decRel _

theorem lt_iff (a b : Mesh Z hw) : a < b ↔ M.mem a.val b.val := by
  rw [lt_iff_le_not_ge]
  exact ⟨fun h => ((le_iff_mem_eq a b).mp h.1).resolve_right (fun e => h.2 (le_of_eq e.symm)),
    fun l => ⟨(le_iff_mem_eq a b).mpr (.inl l),ZF.finite_ordinal_not_le_l pairs zf hw _ b.mem _ l⟩⟩

theorem size_le (fa : Finite_d pairs w A) (fb : Finite_d pairs w B) :
    size Z hw fa ≤ size Z hw fb ↔ card A B := by
  have ea := (size_spec (Z := Z) (hw := hw) fa).2
  have eb := (size_spec (Z := Z) (hw := hw) fb).2
  have inj {X Y : M.Domain} (h : M.Equinumerous pairs X Y) : card X Y :=
    ⟨h.choose,h.choose_spec.1⟩
  exact ⟨fun l => CantorMass.trans Z (inj (ea.symm zf pairs)) (CantorMass.trans Z l (inj eb)),
    fun l => CantorMass.trans Z (inj ea) (CantorMass.trans Z l (inj (eb.symm zf pairs)))⟩

instance : Zero (Mesh Z hw) := ⟨hw.1.1.choose,hw.1.1.choose_spec.2⟩

theorem empty (x : M.Domain) : ¬ M.mem x (0 : Mesh Z hw).val := hw.1.1.choose_spec.1 x

instance : One (Mesh Z hw) := ⟨(hw.1.2 _ (0 : Mesh Z hw).mem).choose,
  (hw.1.2 _ (0 : Mesh Z hw).mem).choose_spec.2⟩

theorem succ_zero : M.SuccessorOf (1 : Mesh Z hw).val (0 : Mesh Z hw).val :=
  (hw.1.2 _ (0 : Mesh Z hw).mem).choose_spec.1

theorem single (x : M.Domain) : M.mem x (1 : Mesh Z hw).val ↔ x = (0 : Mesh Z hw).val := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ succ_zero.predecessor_mem⟩
  exact Z.1.eq_of_same_members _ _ (((succ_zero x).mp h).resolve_left (empty x))

theorem nonneg (a : Mesh Z hw) : 0 ≤ a := inc Z fun x h => (empty x h).elim

theorem pos_iff (a : Mesh Z hw) : 0 < a ↔ ∃ x, M.mem x a.val := by
  refine ⟨fun h => ⟨_,(lt_iff _ _).mp h⟩,?_⟩
  rintro ⟨x,hx⟩
  exact lt_of_le_of_ne a.nonneg (fun e => empty x (e.symm ▸ hx))

theorem size_pos (fa : Finite_d pairs w A) :
    0 < size Z hw fa ↔ ∃ x, M.mem x A := by
  rw [pos_iff]
  have map {X Y} (e : M.Equinumerous pairs X Y) : (∃ x, M.mem x X) → ∃ y, M.mem y Y := by
    rintro ⟨x,hx⟩
    obtain ⟨y,hy,_⟩ := e.choose_spec.1.1.2.2 x hx
    exact ⟨y,hy⟩
  exact ⟨map (size_spec (Z := Z) (hw := hw) fa).2,map ((size_spec (Z := Z) (hw := hw) fa).2.symm zf pairs)⟩

end Mesh
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
