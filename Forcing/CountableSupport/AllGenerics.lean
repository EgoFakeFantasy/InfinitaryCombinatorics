import CheckedInduction

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Miller

variable (P : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (φ : Formula 1 2)
    (read : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η φ ↔ P N C (η.bound 1) (η.bound 0))

variable {ω X b δ F K γ D V : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- Strengthen prefix induction to *all* generics at a cut. Use the
ground table at the greatest condition to represent the induction
predicate, including when γ is ill-founded externally. -/
def AllBefore (ω X b F K γ : M.Domain) : Prop :=
  ∀ i, M.mem i γ → ∀ B R, Entry_d M i B F → Entry_d M i R K →
    ∀ G, Generic_d M B R B G → CheckedAt Z P ω X b B R G

include read in
theorem checked_all_induction (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (closed : φ.FreeClosed) (sys : Row_system_d pairs δ F K b)
    (ord : M.IsOrdinal γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    (step : ∀ i, M.mem i γ → ∀ B R, Entry_d M i B F → Entry_d M i R K →
      AllBefore Z P ω X b F K i → ∀ G, Generic_d M B R B G → CheckedAt Z P ω X b B R G) :
    AllBefore Z P ω X b F K γ := by
  have last := sys.stages γ D V hd hv
  obtain_dep ⟨w, cw, _⟩ := zf_check_l M zf last.base ω
  obtain_dep ⟨x, cx, _⟩ := zf_check_l M zf last.base X
  obtain_dep ⟨H, table⟩ := check_table Z φ closed F K w x γ D
  let η := ((Definable.nilEnv b).push H).push b
  let ψ : UnarySchema 2 := { code := closedₛ entry_m .newest (.bound 1) (.bound 2) }
  have law i (hi : M.mem i γ) B R (hb : Entry_d M i B F) (hr : Entry_d M i R K) :
      ψ.denote η i ↔ ∀ G, Generic_d M B R B G → CheckedAt Z P ω X b B R G := by
    have row := sys.stages i B R hb hr
    have hit : ψ.denote η i ↔ Entry_d M i b H :=
      readₛ entry_sat_l M Z.1 (η.push i) .newest (.bound 1) (.bound 2)
    rw [hit, table]
    constructor
    · rintro ⟨_, _, A, T, ha, ht, _, forced⟩ G g
      have a := sys.conditions.2.1.2 i A B ha hb
      have t := sys.relations.2.1.2 i T R ht hr
      subst A T
      obtain_dep ⟨p, gp⟩ := g.inhabited
      have gb := g.upward p b gp row.base (row.top p (g.proper p gp).1)
      exact (checked_truth Z P φ read closed row.order g gb cw cx).mpr ⟨b, gb, forced⟩
    intro good
    refine ⟨hi, last.base, B, R, hb, hr, row.base, ?_⟩
    have nw := check_name_l M (check_range_l M zf) row.base cw
    have nx := check_name_l M (check_range_l M zf) row.base cx
    apply forces_countable_l row.order zf enum onto φ closed _
      (Fin.cases nx (fun _ => nw)) row.base (fun h => KP.mem_irrefl_d kp B (h ▸ row.base))
    intro G g _ ξ val
    obtain_dep ⟨ez, e, chk, ok⟩ := good G g
    have ew : ξ.bound 1 = e ω := qval_unique_l (val 1) (chk ω w cw)
    have ex : ξ.bound 0 = e X := qval_unique_l (val 0) (chk X x cx)
    exact (read _ ez ξ).mpr (by rw [ew, ex]; exact ok)
  intro a ha A T hA hT
  apply (law a ha A T hA hT).mp
  apply (ord.mem ha).inductionWithin (ψ.denote η)
  · obtain_dep ⟨C, sep⟩ := ZF.separation_exists_d zf ψ.neg η a
    exact ⟨C, fun i => by simpa only [schema_eval, UnarySchema.neg, Formula.satisfies_neg_iff] using sep i⟩
  intro i _ le ih
  have hi := le.elim (fun eq => eq.symm ▸ ha) (fun h => ord.transitive a ha i h)
  obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z sys hd hi
  apply (law i hi B R hb hr).mpr
  apply step i hi B R hb hr
  intro j ji C S hc hs
  exact (law j (ord.transitive i hi j ji) C S hc hs).mp (ih j ji)

end Miller

end InfinitaryCombinatorics.CountableSupport
