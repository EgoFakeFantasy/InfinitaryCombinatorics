import Formalizations.CHBracket.LimitTests

/-!
# The two tests and the exact set of failures in §9

The parameter for the second test need not come from M₀. We first
construct the whole table in M₁, read it back in M₀, and select
one witness per nonempty row there. A collision at the two seeds
would then be unavoidable if the projection were large.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower.Source
variable (S : Source κ) (g : S.Listed) {n m : ℕ}

def fails (a : S.T) (p : Test (n+2)) (v : Fin n → Z)
    (q : Test (m+2)) (w : Fin m → Z) (i t : Stage κ) : Prop :=
  p.atTwo S.W v (a.f t).val (idx i) ∧ q.atTwo S.world w (a.f t).val (idx i)

include g in
theorem failure_table (a : S.T) (s : ∀ t, S.W.SmallObject (K κ) (a.f t).val)
    (p : Test (n+2)) (v : Fin n → Z) (h : ∀ i, v i ∈ S.W.U)
    (q : Test (m+2)) (w : Fin m → Z) (b : ∀ i, w i ∈ S.world.U) :
    ∃ R ∈ S.W.U, ∀ i t, rowOf R i t ↔ S.fails a p v q w i t := by
  have u := DefRel.test2 p (S.j ∘ v) (W := S.world) (fun i => S.maps (h i))
  have r := DefRel.test2 q w b
  have f := ((S.left a).definable S.xbase).pull (fun _ : Fin 1 => (0 : Fin 2))
  obtain ⟨R,c,e⟩ := S.commonRelation g (f.apply ((u.both r).pull ![0,2]))
  refine ⟨R,c,fun i t => (e i t).trans ?_⟩
  change (p.atTwo S.world (S.j ∘ v) ((S.left a).atIndex (DefRel.input S.xbase t)).val (idx i) ∧
    q.atTwo S.world w ((S.left a).atIndex (DefRel.input S.xbase t)).val (idx i)) ↔ _
  rw [Rep.at_input]
  have l : p.atTwo S.W v (a.f t).val (idx i) ↔
      p.atTwo S.world (S.j ∘ v) (S.j (a.f t).val) (S.j (idx i)) :=
    S.embedding.atTwo p v h (a.f t).property (S.seed.src i)
  rw [S.fixed] at l
  exact and_congr l.symm (by change q.atTwo _ _ (S.j (a.f t).val) _ ↔ _;rw [S.fix_small (s t)])

theorem transfer (a : S.T) (s : ∀ t, S.W.SmallObject (K κ) (a.f t).val)
    (p : Test (n+2)) (v : Fin n → Z) (h : ∀ i, v i ∈ S.W.U)
    (q : Test (m+2)) (w : Fin m → Z) (b : ∀ i, w i ∈ S.world.U)
    (clash : ∀ r ∈ S.world.U, S.world.SmallObject (S.j (K κ)) r →
      p.atTwo S.world (S.j ∘ v) r (K κ) →
      q.atTwo (S.second g).world ((S.sigmaMap g).j ∘ w) r (K κ) → False) :
    {i | ¬ ∃ t, S.fails a p v q w i t} ∈ S.d.large := by
  obtain ⟨R,r,e⟩ := S.failure_table g a s p v h q w b
  let A := {i : Stage κ | ∃ t, rowOf R i t}
  have m : subsetCode A ∈ S.W.U := World.projected S.k r
  have l : {i | ¬ ∃ t, S.fails a p v q w i t} = Aᶜ :=
    Set.ext fun i => not_congr (exists_congr fun t => (e i t).symm)
  rw [l]
  refine (S.d.ultra A m).resolve_left fun d => ?_
  obtain ⟨u,k,c⟩ := World.chooseCells S.k r
  let z := a.reindex S.k k
  have small : ∀ i, S.W.SmallObject (K κ) (z.f i).val := fun i => s (u i)
  have hit : ∀ᶠ i in S.U, S.fails a p v q w i (u i) :=
    (show ∀ᶠ i in S.U, i ∈ A from (S.d.measure_iff _ m).mpr d).mono fun i y => (e i _).mp (c i y)
  exact clash (S.collapse z) (S.hit z) (S.small_limit z (Eventually.of_forall small))
    ((S.limit_test p v h z).mpr (hit.mono fun _ t => t.1))
    ((S.double_test g q w b z small).mpr (hit.mono fun _ t => t.2))

end InternalPower.Source
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
