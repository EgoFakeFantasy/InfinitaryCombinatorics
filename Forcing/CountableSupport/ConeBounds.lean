import ConeCofinal

/-! Extract the four inequalities from cones and escape sequences. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Cones
open YesMetaZFC.SetTheory.Internal InternalRelation
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ξ₀ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
variable (I : kpair_convention_l.Interpretation M) in
/-- The two inequalities on an index set which matter for COB.
The cardinal estimates allow either inequality to be strict. -/
set_predicate Index_d / index_m (D E κ θ) in M using I :=
  ⟪Directed_d(D,E,κ) ∧ Dominates_d(D,D,E,θ)⟫

theoremₛ directed_below (dir : Directed_d pairs D E κ) (lt : M.mem μ κ) :
    (system M D D E).dual.Below pairs μ := by
  intro A small sub
  obtain_dep ⟨j,hj,after⟩ := dir μ lt A sub small
  exact ⟨j,hj,fun i hi no => no (after i hi)⟩

/-- Both halves for an arbitrary cone, even when the existence
of the two minima has not yet been supplied. -/
theoremₛ cob_bounds (k : ord κ) (t : ord θ)
    (index : Index_d pairs D E κ θ) (cone : COB_d pairs X Y R D E) :
    (∀ μ, M.mem μ κ → ¬ Unbounded_d pairs X Y R μ) ∧ Dominates_d pairs X Y R θ := by
  have m := (cob_reduces Z).mp cone
  exact ⟨fun _ lt => below_iff.mp (m.dual.below Z (k.mem lt)
    (directed_below Z index.1 lt)),m.upper Z t index.2⟩

theoremₛ escape_bounds (k : ord κ) (t : ord θ)
    (index : Index_d pairs D E κ θ) (h : Escape_d pairs X Y R D E f) :
    Unbounded_d pairs X Y R θ ∧ ∀ μ, M.mem μ κ → ¬ Dominates_d pairs X Y R μ := by
  have m := (escape_reduces Z).mp ⟨f,h⟩
  refine ⟨m.upper Z t index.2,fun μ lt => ?_⟩
  have low := m.dual.below Z (k.mem lt) (directed_below Z index.1 lt)
  rintro ⟨A,cap,sub,hit⟩
  obtain_dep ⟨x,hx,no⟩ := low A cap sub
  obtain_dep ⟨y,hy,ok⟩ := hit x hx
  exact no y hy (fun bad => bad ok)

/-- Use separate escape sequences for the upper bound on b and
the lower bound on d. They need not be restrictions of one family. -/
theoremₛ exact_numbers (cb : M.IsCardinal pairs b) (cd : M.IsCardinal pairs d)
    (index : Index_d pairs D E b d) (cone : COB_d pairs X Y R D E)
    (first : Index_d pairs P Q b b) (escape : Escape_d pairs X Y R P Q f)
    (last : Index_d pairs A B d d) (escape' : Escape_d pairs X Y R A B g) :
    Numbers_d pairs X Y R b d := by
  have h := cob_bounds Z cb.1 cd.1 index cone
  exact ⟨cb,(escape_bounds Z cb.1 cb.1 first escape).1,h.1,cd,h.2,
    (escape_bounds Z cd.1 cd.1 last escape').2⟩

end Cones
end InfinitaryCombinatorics.CountableSupport
