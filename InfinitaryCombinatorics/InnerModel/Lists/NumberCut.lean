import InfinitaryCombinatorics.InnerModel.Lists.LevelArchives
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalEnumeration
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

/-! # The exact cut of the ordinals numbered by a predicate level

The definition uses genuine graphs in the indicated level. The proof
only uses rudimentary closure and separation there. In particular the
level need not be a model of ZF, or even of KP.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}

open YesMetaZFC.SetTheory.Internal

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate IndexedAt / indexedAt_m (χ Y b) in M using I :=
  ⟪∃ f ∈ Y, Formula.satisfies_isInjectionFromTo_iff(f,b,χ)⟫

set_predicate NumberCut / numberCut_m (χ μ Y d) in M using I :=
  ⟪χ ∈ d ∧ d ∈ μ ∧ ∀ b ∈ μ, IndexedAt(χ,Y,b) ↔ b ∈ d⟫

end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {χ μ A Y b d e : M.Domain}

theoremₛ NumberCut.unique (h : NumberCut I χ μ Y d) (g : NumberCut I χ μ Y e)
    (mo : M.IsOrdinal μ) : d = e := by
  refine Z.1.eq_of_same_members _ _ (fun x => ⟨fun xd => ?_, fun xe => ?_⟩)
  · have xm := mo.transitive d h.2.1 x xd
    exact (g.2.2 x xm).mp ((h.2.2 x xm).mpr xd)
  · have xm := mo.transitive e g.2.1 x xe
    exact (h.2.2 x xm).mp ((g.2.2 x xm).mpr xe)

variable (ext : Extensional M) in
private set_predicate OnDiagonal / onDiagonal_m (p a) in M using ext :=
  ⟪∃ x ∈ a, kpair0_sat_l(p,x,x)⟫

theoremₛ indexed_self (mo : M.IsOrdinal μ) (lev : Ja_value_d A μ Y)
    (cy : M.mem χ Y) : IndexedAt I χ Y χ := by
  obtain_dep ⟨D,dy,prod⟩ := ja_prod_l k (ja_value_closed_l K mo lev).1 cy cy
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ onDiagonal_m .newest (.bound 1)
    delta0 := deltaₛ .existsMem _ (kpair0_delta_l ..) }
  let ρ : Env M 1 := ⟨fun _ => χ,fun _ => χ⟩
  have sat p : φ.toUnarySchema.denote ρ p ↔ OnDiagonal (M := M) p χ := by
    simp only [φ,schema_read,onDiagonal_sat_l Z.1]; rfl
  obtain_dep ⟨f,fy,read⟩ := ja_separation_l Z mo lev dy φ ρ (fun _ => cy)
  obtain_dep ⟨g,fn,diag⟩ := fn0_identity_l k χ
  have eq : f = g := by
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro pf
      obtain_dep ⟨x,xc,px⟩ := (sat p).mp ((read p).mp pf).2
      obtain_dep ⟨q,qx,qg⟩ := (diag x x).mpr ⟨xc,rfl⟩
      exact kpair_unique_l M Z.1 qx px ▸ qg
    · intro pg
      obtain_dep ⟨x,xc,y,yc,t⟩ := fn.1 p pg
      have h := ((diag x y).mp ⟨p,t,pg⟩).2
      subst y
      exact (read p).mpr ⟨(prod p).mpr ⟨x,xc,x,xc,t⟩,(sat p).mpr ⟨x,xc,t⟩⟩
  subst f
  exact ⟨g,fy,fn0_function_l k fn,fun i j x ix jx =>
    ((diag i x).mp ix).2.trans ((diag j x).mp jx).2.symm⟩

theoremₛ number_cut (mo : M.IsOrdinal μ) (cm : M.mem χ μ) (lev : Ja_value_d A μ Y)
    (missing : ¬ Numbered I χ μ Y) : ∃ d, NumberCut I χ μ Y d := by
  have cy := ja_value_ordinals_l K mo lev χ cm
  have dec {x y : M.Domain} (xm : M.mem x μ) (ym : M.mem y μ)
      (xy : M.mem x y) (hy : IndexedAt I χ Y y) : IndexedAt I χ Y x := by
    obtain_dep ⟨f,fy,inj⟩ := hy
    exact ja_restrict_injection_l Z mo lev fy (ja_value_ordinals_l K mo lev _ xm) cy inj
      ((mo.mem ym).transitive _ xy)
  have miss : ∃ b, M.mem b μ ∧ ¬ IndexedAt I χ Y b := by
    apply Classical.byContradiction
    intro no
    exact missing (fun b bm => Classical.byContradiction fun h => no ⟨b,bm,h⟩)
  obtain_dep ⟨b,bm,hb⟩ := miss
  obtainₛ T, read := ⟪x ∈ μ | ¬ IndexedAt(χ,Y,x)⟫ using I
  obtain_dep ⟨δ,dt,min⟩ := KP.mem_minimal_exists_d k ⟨b,(read b).mpr ⟨bm,hb⟩⟩
  have ⟨dm,nd⟩ := (read δ).mp dt
  have test (x) (xm : M.mem x μ) : IndexedAt I χ Y x ↔ M.mem x δ := by
    refine ⟨fun hx => ?_,fun xd => Classical.byContradiction fun no =>
      min x ((read x).mpr ⟨xm,no⟩) xd⟩
    rcases KP.ordinal_trichotomy_l k (mo.mem xm) (mo.mem dm) with eq | lt | gt
    · exact (nd (eq ▸ hx)).elim
    · exact lt
    · exact (nd (dec dm xm gt hx)).elim
  exact ⟨δ,(test χ cm).mp (indexed_self Z mo lev cy),dm,test⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
