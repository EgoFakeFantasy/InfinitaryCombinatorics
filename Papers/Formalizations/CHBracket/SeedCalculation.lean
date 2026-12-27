import Formalizations.CHBracket.FixedHeredity

/-!
# The choice of a witness is the same in both transfers

If f(i) has hereditary size below κ then j fixes f(i). Moreover
r = j(f)(κ) has hereditary size below j(κ) in M₁, so k fixes r.
It follows that σ(f)(κ) is exactly r. The corresponding test for
the set of bad indices uses the very same original measure.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}


namespace Test

def smallObject : Test 2 :=
  .ex (.both (.allIn 0 (.allIn 0 (.mem 0 2))) (.both (.mem 1 0)
    (.exIn 2 (.ex (Matching.test.sub ![0,1,2])))))

theorem smallObject_iff (W : World) (δ x : Z) :
    smallObject.eval W ![x,δ] ↔ W.SmallObject δ x := by
  change (∃ H ∈ W.U, (∀ i ∈ H, ∀ z ∈ i, z ∈ H) ∧ x ∈ H ∧
    ∃ α ∈ δ, ∃ G ∈ W.U, Matching.Exact α H G) ↔ _
  exact ⟨fun ⟨_,h,t,l,r⟩ => ⟨_,h,fun _ b _ e => t _ b _ e,l,r⟩,
    fun ⟨_,h,t,l,r⟩ => ⟨_,h,fun _ b _ e => t.subset_of_mem b e,l,r⟩⟩

end Test

namespace InternalPower.Source
variable (S : Source κ) (g : S.Listed)

theorem small_limit (a : S.T) (m : ∀ᶠ i in S.U, S.W.SmallObject (K κ) (a.f i).val) :
    S.world.SmallObject (S.j (K κ)) (S.collapse a) := by
  let b := S.const ⟨K κ,S.k⟩
  obtain ⟨i,e,t⟩ := ((S.test_los Test.smallObject ![a,b]).and m).exists
  have eq₁ : (fun z => S.collapse (![a,b] z)) = ![S.collapse a,S.collapse b] := by
    funext z
    fin_cases z <;> rfl
  have eq₂ : (fun z => ((![a,b] z).f i).val) = ![(a.f i).val,K κ] := by
    funext z
    fin_cases z <;> rfl
  rw [eq₁,eq₂,Test.smallObject_iff,Test.smallObject_iff] at e
  rw [S.j_val ⟨_,S.k⟩]
  exact e.mpr t

theorem same_code (a : S.T) (fix : ∀ i, S.j (a.f i).val = (a.f i).val) :
    (S.left a).code = a.code :=
  congrArg graphOn (funext fix)

theorem same_witness (a : S.T) (h : ∀ i, S.W.SmallObject (K κ) (a.f i).val) :
    a.code ∈ S.world.U ∧ (S.kMap g).j (S.collapse a) = S.collapse a ∧
    ∀ y ∈ (S.second g).world.U,
      (K κ).pair y ∈ (S.sigmaMap g).j a.code ↔ S.collapse a = y := by
  have e := S.same_code a fun i => S.fix_small (h i)
  have f := S.factor_small g (S.small_limit a (Eventually.of_forall h))
  refine ⟨e ▸ (S.left a).graph,f,fun y m => ?_⟩
  have t := (S.second g).seed_value (S.left a) m
  rw [e,← S.factor_at g,f] at t
  exact t

theorem at_seed {T : Z} (m : T ∈ S.W.U) :
    K κ ∈ S.j T ↔ ∀ᶠ i in S.U, idx i ∈ T := by
  rw [S.j_val ⟨_,m⟩,← S.diagonal,S.collapse_mem]
  rfl

theorem same_indices {A : Z} (a : A ∈ S.W.U) (s : A ⊆ K κ) :
    A ∈ S.world.U ∧ (K κ ∈ (S.sigmaMap g).j A ↔ K κ ∈ S.j A) :=
  ⟨S.forward s a,((S.second g).at_seed (S.forward s a)).trans (S.at_seed a).symm⟩

theorem same_large {A : Set (Stage κ)} (a : subsetCode A ∈ S.W.U) :
    K κ ∈ (S.sigmaMap g).j (subsetCode A) ↔ A ∈ S.d.large := by
  refine (S.same_indices g a (code_subset _)).2.trans ((S.at_seed a).trans ?_)
  exact (eventually_congr (Eventually.of_forall fun _ => mem_code)).trans (S.d.measure_iff _ a)

end InternalPower.Source
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
