import InfinitaryCombinatorics.PCF.SpectralRankSystem
import InfinitaryCombinatorics.PCF.SpectralBuckets

/-!
# A local width allowance around each test

A single light book can be removed from the accounting everywhere.
The remaining labels are counted separately on each test, not across
the whole spectrum. There need not be a common width for the tests.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X D : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : D → Cardinal.{u}} {δ θ : Cardinal.{u}} {G : X → Set I} {T : D → Set I}

variable {Λ : Set Cardinal.{u}}

/-- The inner rows at the listed labels can be chosen with strictly
bounded load, without any restriction on the other labels. -/
theorem LightBook.rows (book : LightBook a Λ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (inj : Function.Injective b) (hb : ∀ x, Possible a (b x)) :
    ∃ G : X → Set I, (∀ x, Generates a (b x) (G x)) ∧
      ∀ i, #{x // b x ∈ Λ ∧ i ∈ G x} < a i := by
  classical
  obtain ⟨Y,d,B,cover,gen,inc⟩ := book
  choose t ht using fun x (h : b x ∈ Λ) => cover h
  choose A hA using fun x => progressive_generator hr hp (hb x)
  let G (x : X) := if h : b x ∈ Λ then B (t x h) else A x
  refine ⟨G,fun x => ?_,fun i => ?_⟩
  · unfold G
    split
    · rename_i h
      exact ht x h ▸ gen (t x h)
    exact hA x
  let Z := {x | b x ∈ Λ ∧ i ∈ G x}
  have step (x : Z) : i ∈ B (t x.val x.property.1) := by
    simpa only [G,dif_pos x.property.1] using x.property.2
  let f (x : Z) := (⟨t x.val x.property.1,step x⟩ : {y // i ∈ B y})
  have hi : Function.Injective f := by
    intro x y e
    exact Subtype.ext (inj ((ht _ x.property.1).symm.trans
      ((congrArg d (congrArg Subtype.val e)).trans (ht _ y.property.1))))
  exact (mk_le_of_injective hi).trans_lt (inc i)

/-- All labels outside the light book that occur on a fixed support. -/
def freshSpectrum (a : I → Cardinal.{u}) (Λ : Set Cardinal.{u})
    (S : Set I) : Set Cardinal.{u} := {ν | OnSupport a S ν ∧ ν ∉ Λ}

/-- With at most χ fresh labels per test, every excess column on this
test is confined to factors at most χ. -/
theorem spectralExcess.prefix (hr : ∀ i, (a i).IsRegular)
    (inj : Function.Injective b)
    (low : ∀ i, #{x // b x ∈ Λ ∧ i ∈ G x} < a i)
    {S : Set I} (size : #(freshSpectrum a Λ S) ≤ lift.{u+1} θ) :
    spectralExcess a b G S ⊆ {i | a i ≤ θ} := by
  classical
  intro i hi
  change a i ≤ θ
  by_contra! h
  let A := {x | b x ∈ Λ ∧ i ∈ G x}
  let B := {x | OnSupport a S (b x) ∧ b x ∉ Λ}
  have cap : #B ≤ θ := by
    apply (lift_le.{u+1,u}).mp
    refine le_trans ?_ size
    rw [← lift_id'.{u,u+1} #(freshSpectrum a Λ S),lift_mk_le']
    exact ⟨⟨fun x => ⟨b x.val,x.property⟩,
      fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))⟩⟩
  have sub : spectralColumn a b G S i ⊆ A ∪ B := by
    intro x hx
    by_cases test : b x ∈ Λ
    · exact Or.inl ⟨test,hx.2⟩
    exact Or.inr ⟨hx.1,test⟩
  exact hi.2.not_gt ((mk_le_mk_of_subset sub).trans_lt
    ((mk_union_le _ _).trans_lt (add_lt_of_lt (hr i).aleph0_le (low i) (cap.trans_lt h))))

end InfinitaryCombinatorics.PCF
