import CheckedLaw
import CheckedIteration
import FrechetLinked

/-! Using the same two-parameter preservation proof at every stage. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CheckedLaw
variable {w X b D V F K δ γ : M.Domain}
variable (θ : UnarySchema 2) (ψ : BinarySchema 0)

variable (P : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (read : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η ψ.code.erase ↔ P N C (η.bound 1) (η.bound 0))

def Step : Prop :=
  ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 3),
    Formula.satisfies η θ.code.erase → ∀ (w X : N.Domain) (G : N.Domain → Prop),
    N.IsOmega w → Generic_d N (η.bound 1) (η.bound 2) (η.bound 1) G → P N C w X →
    Cond_order_d N (η.bound 1) (η.bound 2) (η.bound 1) ∧
    Miller.CheckedAt C P w X (η.bound 0) (η.bound 1) (η.bound 2) G

theoremₛ of_sigma (preserve : ∀ (N : Structure.{u}) (C : N.Models ZFC) {w D V b X : N.Domain}
    {U : N.Domain → Prop}, N.IsOmega w → Cond_order_d N D V D → Frechet.Sigma_d (pairing C) w D V →
    Generic_d N D V D U → U b → P N C w X → Miller.CheckedAt C P w X b D V U)
    (spec : Definable.Ordered.{u} θ)
    (sigma : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 3),
      Formula.satisfies η θ.code.erase → ∀ w, N.IsOmega w →
        Cond_order_d N (η.bound 1) (η.bound 2) (η.bound 1) ∧
        Frechet.Sigma_d (pairing C) w (η.bound 1) (η.bound 2)) : Step.{u} θ P := by
  intro N C η sat w X U hw gen initial
  have top := (spec.valid N C η sat).2
  obtain ⟨O,cover⟩ := sigma N C η sat w hw
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward p _ hp top.1 (top.2 p (gen.proper p hp).1)
  exact ⟨O,preserve N C hw O cover gen gb initial⟩

def High : Prop :=
  ∀ (N : Structure.{u}) (C : N.Models ZFC) {w X b δ F K γ D V : N.Domain} {U : N.Domain → Prop},
    N.IsOmega w → Row_system_d (pairing C) δ F K b →
    Row_system_supp_d (pairing C) true w F → Proper_d (pairing C) w D V D → BoundedLimit C w γ →
    Entry_d N γ D F → Entry_d N γ V K → Generic_d N D V D U →
    Miller.Before C P w X b F K U γ → Miller.CheckedAt C P w X b D V U

def Low : Prop :=
  ∀ (N : Structure.{u}) (C : N.Models ZFC) {w X b δ F K γ D V : N.Domain} {U : N.Domain → Prop},
    N.IsOmega w → Row_system_d (pairing C) δ F K b →
    Row_system_supp_d (pairing C) false w F → N.IsCofinality (pairing C) w γ →
    Entry_d N γ D F → Entry_d N γ V K → Generic_d N D V D U →
    Miller.Before C P w X b F K U γ → Miller.CheckedAt C P w X b D V U

include read in
/-- A single row induction for checked properties with a one-factor law
and separate proofs at the two kinds of limit. -/
theoremₛ iteration (spec : Definable.IsCCC.{u} θ) (keep : Step θ P)
    (high : High P) (low : Low P) : AllRows θ P := by
  intro N Z w X b δ F K γ D V U hw initial it hd hv gen
  apply Miller.checked_iteration_for Z P ψ.code.erase read ψ.code.closed hw it.1 initial _ _ _ hd hv gen
  · intro i j C S B R succ hc hs hb hr G g old
    exact Miller.checked_factor_for Z spec.toOrdered P ψ.code.erase read keep
      hw it succ hc hs hb hr g old
  · intro i B R hb hr lim G g prev
    have proper := ccc_proper_l (it.1.stages i B R hb hr).order Z hw
      (Definable.chain Z θ spec hw it i B R hb hr)
    exact high N Z hw it.1 (finite_domains Z hw it.2.1) proper lim hb hr g prev
  intro i B R hb hr cf G g prev
  exact low N Z hw it.1 it.2.1 cf.2 hb hr g prev

end CheckedLaw

end InfinitaryCombinatorics.CountableSupport
