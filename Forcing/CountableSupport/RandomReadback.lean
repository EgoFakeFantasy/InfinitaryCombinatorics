import RandomReaders
import RandomComparison

/-! Eventual avoidance expressed on the original forcing order. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomCode
open CantorMass Bounding
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (I : kpair_convention_l.Interpretation M)

/-- A tail on a single colour, tested only at decided digits. -/
set_predicate Miss_d / miss_m (w E J x k j H p) in M using I :=
  ⟪∀ i ∈ w, i ∉ k → entry_sat_l(i,j,J) →
    ∀ v, Bounding.mark_sat_l(H,i,v,p) → ¬ lit_sat_l(E,i,v,x)⟫

set_predicate Shield_d / shield_m (w E J x k l H p) in M using I :=
  ⟪∀ j ∈ l, Miss_d(w,E,J,x,k,j,H,p)⟫
end

def Misses (I : kpair_convention_l.Interpretation M) (w E J x H : M.Domain)
    (Ω : M.Domain → Prop) : Prop :=
  ∃ j, M.mem j w ∧ ∃ k, M.mem k w ∧ ∀ p, Ω p → Miss_d I w E J x k j H p

variable {Ω : M.Domain → Prop}

include Z in
theoremₛ generic_digit (dec : Decisions_d M w D V H)
    (gen : Generic_d M D V D Ω) (gb : Ω b) (hi : M.mem i w) :
    ∃ p, Ω p ∧ ∃ v, M.mem v w ∧ Mark_d M H i v p := by
  obtainₛ A,cut := ⟪p ∈ D | ∃ v ∈ w, Bounding.mark_sat_l(H,i,v,p)⟫
  obtain_dep ⟨p,hp,ha⟩ := gen.meets b gb A (by
    intro r hr
    obtain_dep ⟨q,hq,qr,v,hv,m⟩ := dec.2.1 r hr.1 i hi
    exact ⟨q,⟨hq,fun eq => KP.mem_irrefl_d kp D (eq ▸ hq),qr⟩,(cut q).mpr ⟨hq,v,hv,m⟩⟩)
  exact ⟨p,hp,((cut p).mp ha).2⟩

variable {N : Structure.{u}} (z : N.Models ZFC)
    (a₀ : M.Domain → N.Domain) (inj : Function.Injective a₀)
    (all : ∀ a y, N.mem y (a₀ a) ↔ ∃ t, M.mem t a ∧ a₀ t = y)

include inj all in
/-- The test can be new and the point old. Neither its digits as a
sequence nor the generic filter are pulled back to a ground set. -/
theoremₛ misses_iff (hw : M.IsOmega w) (nat : N.IsOmega (a₀ w))
    (alpha : Alphabet_d pairs w E) (dec : Decisions_d M w D V H)
    (gen : Generic_d M D V D Ω) (gb : Ω b)
    {g : N.Domain} (fn : N.IsSetFunctionFromTo (pairing z) g (a₀ w) (a₀ w))
    (read : ∀ p, Ω p → ∀ i v, Mark_d M H i v p → Entry_d N (a₀ i) (a₀ v) g) :
    Misses pairs w E J x H Ω ↔ ¬ Recurs_d (pairing z) (a₀ w) (a₀ E) (a₀ J) g (a₀ x) := by
  rw [read_new Z z a₀ inj all hw nat alpha fn]
  constructor
  · rintro ⟨j,hj,k,hk,no⟩ bad
    obtain_dep ⟨i,hi,ik,ij,v,iv,yes⟩ := bad j hj k hk
    obtain_dep ⟨p,hp,u,_,mark⟩ := generic_digit Z dec gen gb hi
    have eq := inj (fn.1.2 _ _ _ iv (read p hp i u mark))
    subst u
    exact no p hp i hi ik ij v mark yes
  intro safe
  apply Classical.byContradiction
  intro bad
  apply safe
  intro j hj k hk
  apply Classical.byContradiction
  intro no
  exact bad ⟨j,hj,k,hk,fun p hp i hi ik ij v m h =>
    no ⟨i,hi,ik,ij,v,read p hp i v m,h⟩⟩

include inj all in
theoremₛ misses_of_reader (hw : M.IsOmega w) (nat : N.IsOmega (a₀ w))
    (alpha : Alphabet_d pairs w E) (dec : Decisions_d M w D V H)
    (gen : Generic_d M D V D Ω) (gb : Ω b)
    {G : N.Domain} (filter : ∀ y, N.mem y G ↔ ∃ p, Ω p ∧ a₀ p = y)
    {g : N.Domain} (fn : N.IsSetFunctionFromTo (pairing z) g (a₀ w) (a₀ w))
    (read : Reads_d N G g (a₀ H)) :
    Misses pairs w E J x H Ω ↔ ¬ Recurs_d (pairing z) (a₀ w) (a₀ E) (a₀ J) g (a₀ x) :=
  misses_iff Z z a₀ inj all hw nat alpha dec gen gb fn
    (fun p hp _ _ h => read _ ((filter _).mpr ⟨p,hp,rfl⟩) _ _ (mark_image a₀ all h))

end RandomCode
end InfinitaryCombinatorics.CountableSupport
