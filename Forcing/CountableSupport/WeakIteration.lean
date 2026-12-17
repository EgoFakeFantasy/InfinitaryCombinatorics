import WeakLimit
import CheckedIteration
import DominatingRows

/-! Preserving unboundedness through an arbitrary internal finite support iteration. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WeakBounding
open YesMetaZFC.SetTheory.Combinatorics
variable {w X N b B R D V F K H G L p f g k n δ γ α : M.Domain}

variable {U : M.Domain → Prop}

def Property (N : Structure.{u}) (C : N.Models ZFC) : N.Domain → N.Domain → Prop :=
  UnboundedFamily (pairing C)

noncomputable def formula : Formula 1 2 := Values.unbFamily_m (.bound 1) .newest

theoremₛ read (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2) :
    Formula.satisfies η formula ↔ Property N C (η.bound 1) (η.bound 0) :=
  Values.unbFamily_sat_l (pairing C) C.1 η (.bound 1) .newest

theorem closed : formula.FreeClosed := Values.unbFamily_m_freeClosed _ _ rfl rfl

variable (θ : UnarySchema 2)

/-- At a successor the incoming family may be a proper subfamily
of the preceding row's Baire space. -/
def Step : Prop :=
  ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 3),
    Formula.satisfies η θ.code.erase → ∀ (w X : N.Domain) (G : N.Domain → Prop),
    N.IsOmega w → Generic_d N (η.bound 1) (η.bound 2) (η.bound 1) G → Property N C w X →
    Cond_order_d N (η.bound 1) (η.bound 2) (η.bound 1) ∧
    UnboundedAt C w X (η.bound 0) (η.bound 1) (η.bound 2) G

/-- Finite support iteration of a definable ccc factor preserving
unbounded families. The original family need only be countably directed
in the ground. All rows, including intermediate singular limits, are
covered by induction on the internal row graph. -/
theoremₛ iteration (spec : Definable.IsCCC.{u} θ) (step : Step.{u} θ)
    (hw : M.IsOmega w) (ub : UnboundedFamily pairs w X) (directed : Directed pairs w X)
    (it : Row_iteration_d pairs false w b (successor (Definable.nameSchema θ))
      (Definable.nilEnv w) δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    UnboundedAt Z w X b D V U := by
  have proper i B R (hb : Entry_d M i B F) (hr : Entry_d M i R K) :=
    ccc_proper_l (it.1.stages i B R hb hr).order Z hw
      (Definable.chain Z θ spec hw it i B R hb hr)
  apply Miller.checked_iteration_for Z Property formula read closed hw it.1 ub _ _ _ hd hv gen
  · intro i j C S B R succ hc hs hb hr G g old
    exact Miller.checked_factor_for Z spec.toOrdered Property formula read step
      hw it succ hc hs hb hr g old
  · intro i B R hb hr lim G g prev
    exact (unbounded_limit_for Z hw it.1 (finite_domains Z hw it.2.1)
      (proper i B R hb hr) lim hb hr g ub.1).mpr (Miller.Before.cofinal Z Property it.1 hb prev)
  intro i B R hb hr low G g prev
  exact limit Z hw it.1 it.2.1 (proper i B R hb hr) low.2 hb hr g ub.1 directed prev

end WeakBounding


end InfinitaryCombinatorics.CountableSupport
