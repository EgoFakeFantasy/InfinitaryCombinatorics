import QuotientAdvance

/-! Finite sets of possible moves for an internal P-point argument. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace PPoint
open RowQuotient
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W K V R G U : M.Domain}

/-- V is the transition relation on Q and H records the bits at a
state. V need not be transitive. Keep one target from the base for
each state, independent of the length of the next request. -/
theoremₛ targets (all : ∀ p, M.mem p Q → ∃ X, M.mem X D ∧ Possible_d M w Q V H p X) :
    ∃ G, M.IsSetFunctionFromTo pairs G Q D ∧
      ∀ p X, Entry_d M p X G → Possible_d M w Q V H p X := by
  let ρ := ((((Definable.nilEnv w).push w).push Q).push V).push H
  let φ : BinarySchema 4 := {
    code := closedₛ RowQuotient.possible_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel p X : φ.denote ρ p X ↔ RowQuotient.Possible_d M w Q V H p X :=
    readₛ RowQuotient.possible_sat_l M Z.1 ((ρ.push p).push X)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := Q) (Y := D) (by
    intro p hp
    obtain_dep ⟨X,xd,good⟩ := all p hp
    exact ⟨X,xd,(rel p X).mpr good⟩)
  exact ⟨G,fn,fun p X px => (rel p X).mp (pick p X px)⟩

variable (M : Structure.{u}) in
set_predicate Expand_d / expand_m (V H G n E F) in M :=
  ⟪E ⊆ F ∧ ∀ p ∈ E, ∀ X, entry_sat_l(p,X,G) →
    ∃ q ∈ F, entry_sat_l(q,p,V) ∧ ∀ i ∈ n, i ∈ X → entry_sat_l(i,q,H)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Grow_d / grow_m (w Q V H G n E) in M using I :=
  ⟪E ⊆ Q → ∃ F, F ⊆ Q ∧ finite_sat_l(w,F) ∧ expand_sat_l(V,H,G,n,E,F)⟫

/-- At step n add one response to each of the finitely many
states reached earlier. The schedule is built before diagonalizing. -/
theoremₛ grow (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo pairs G Q D)
    (law : ∀ p X, Entry_d M p X G → Possible_d M w Q V H p X)
    (hn : M.mem n w) (fin : Finite_d pairs w E) :
    Grow_d pairs w Q V H G n E := by
  let ρ := ((((((Definable.nilEnv w).push w).push Q).push V).push H).push G).push n
  let φ : UnarySchema 6 := {
    code := closedₛ grow_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel A : φ.denote ρ A ↔ Grow_d pairs w Q V H G n A :=
    readₛ grow_sat_l pairs Z.1 (ρ.push A)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply (rel E).mp
  apply ZF.finite_ind_l pairs zf hw φ ρ _ _ E fin
  · intro A empty
    exact (rel A).mpr fun sub => ⟨A,sub,ZF.finite_empty_l pairs zf hw empty,fun _ h => h,
      fun p hp => (empty p hp).elim⟩
  intro A p B _ ih add
  apply (rel B).mpr
  intro sub
  obtain_dep ⟨F,fq,small,af,ok⟩ := (rel A).mp ih fun x h => sub x ((add x).mpr (.inl h))
  have hp := sub p ((add p).mpr (.inr rfl))
  obtain_dep ⟨X,_,px⟩ := fn.2.2 p hp
  obtain_dep ⟨q,hq,qp,hit⟩ := law p X px n hn
  obtainₛ I,ip := ⟪F ∪ {p}⟫
  obtainₛ J,iq := ⟪I ∪ {q}⟫
  have ij : M.MemberSubset I J := fun x h => (iq x).mpr (.inl h)
  have fj : M.MemberSubset F J := fun x h => ij x ((ip x).mpr (.inl h))
  refine ⟨J,?_,ZF.finite_insert_l pairs zf hw (ZF.finite_insert_l pairs zf hw small ip) iq,?_,?_⟩
  · intro x h
    rcases (iq x).mp h with hi | rfl
    · rcases (ip x).mp hi with hf | rfl
      · exact fq x hf
      exact hp
    exact hq
  · intro x h
    rcases (add x).mp h with ha | rfl
    · exact fj x (af x ha)
    exact ij _ ((ip _).mpr (.inr rfl))
  intro r hr Y ry
  rcases (add r).mp hr with ha | rfl
  · obtain_dep ⟨s,hs,rs,marks⟩ := ok r ha Y ry
    exact ⟨s,fj s hs,rs,marks⟩
  have eq := fn.1.2 _ X Y px ry
  subst Y
  exact ⟨q,(iq q).mpr (.inr rfl),qp,hit⟩

end PPoint
end InfinitaryCombinatorics.CountableSupport
