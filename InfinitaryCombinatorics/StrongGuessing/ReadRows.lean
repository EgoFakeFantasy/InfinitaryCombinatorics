import InfinitaryCombinatorics.StrongGuessing.ReadTargets

/-! # Reading built-in guessing on the same square graph

Restriction to the limit domain preserves the guessing clause.
The model needs a code for the entire family of target sets and
a code for the target club. No code for a new sequence is chosen
when the target changes.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.StrongGuessing
open InfinitaryCombinatorics.Jensen.StrongGuessing

universe u v

namespace Ordinals
variable {M : Structure.{v}} (E : Ordinals.{u,v} M)
variable {α β θ δ : Ordinal.{u}} {κ : Cardinal.{u}}
variable {A B C D F P S τ r i : M.Domain}
variable {x y z : θ.ToType}


variable {a : α.ToType → Set θ.ToType} {b : θ.ToType → Set θ.ToType}

def JointGuesses (α : Ordinal.{u}) {θ : Ordinal.{u}}
    (sets : (α.ToType → Set θ.ToType) → Prop) (clubs : Set θ.ToType → Prop)
    (b : θ.ToType → Set θ.ToType) : Prop :=
  ∀ a, sets a → (∀ i, IsCofinal (a i)) → ∀ d, clubs d → IsClub d →
    ∀ δ < α, Order.IsSuccLimit δ →
      ∃ z, Limit z ∧ typeLT (b z) = δ ∧ CorrectGaps a d (b z)

variable {E}

theorem Graph.realizes_iff (g : E.Graph b S F P) (t : E.RelationGraph a A) (lt : δ < α) :
    Realizes_d (pairs E.zf) (E.val θ) F A D (E.val δ) ↔
      ∃ z, Limit z ∧ typeLT (b z) = δ ∧ CorrectGaps a (E.row θ D) (b z) := by
  constructor
  · rintro ⟨z,m,l,C,r,e,p,h⟩
    obtain ⟨x,rfl⟩ := E.points m
    refine ⟨x,E.point_limit_iff.mp l,?_⟩
    rw [← g.read x C e]
    exact ⟨E.injective (E.rank_value (g.sub e) p).symm,(E.correct_iff t (g.sub e) p lt).mp h⟩
  rintro ⟨x,l,u,h⟩
  obtain ⟨C,e⟩ := g.get l
  obtain ⟨v,r,k⟩ := or_subset_rank_l (pairs E.zf) E.zf (E.ordinal _) (g.sub e)
  rw [← g.read x C e] at u h
  have eq : v = E.val δ := (E.rank_value (g.sub e) k).trans (congrArg E.val u)
  subst v
  exact ⟨_,E.point_mem x,E.point_limit_iff.mpr l,C,r,e,k,(E.correct_iff t (g.sub e) k lt).mpr h⟩

theorem Graph.guesses_iff [NoMaxOrder θ.ToType] (g : E.Graph b S F P) (α : Ordinal.{u}) :
    Guesses_d (pairs E.zf) (E.val α) (E.val θ) F ↔
      JointGuesses α E.HasRelation E.HasSubset b := by
  constructor
  · rintro h a ⟨A,r⟩ co _ ⟨D,s,rfl⟩ c δ lt l
    exact (g.realizes_iff r lt).mp
      (h _ _ ((E.target_iff r s).mpr ⟨co,c⟩) _ (E.into lt) (E.ordinal_limit_iff.mpr l))
  intro h A D d i m l
  obtain ⟨δ,lt,rfl⟩ := (E.members _ _).mp m
  have r : E.RelationGraph (E.readRelation α θ A) A := ⟨d.1,fun _ _ => Iff.rfl⟩
  have s := d.2.2.1.1
  obtain ⟨co,c⟩ := (E.target_iff r s).mp d
  exact (g.realizes_iff r lt).mpr
    (h _ ⟨_,r⟩ co _ ⟨_,s,rfl⟩ c δ lt (E.ordinal_limit_iff.mp l))

theorem built_in_iff (E : Ordinals.{u,v} M) (α θ : Ordinal.{u}) [NoMaxOrder θ.ToType] :
    Exists_d (pairs E.zf) (E.val α) (E.val θ) ↔
      ∃ b : θ.ToType → Set θ.ToType,
        E.Represented b ∧ ShortClubs α b ∧ JointGuesses α E.HasRelation E.HasSubset b := by
  constructor
  · rintro ⟨F,f,h⟩
    obtain ⟨S,s⟩ := limits E.zf _ (E.ordinal θ)
    obtain ⟨G,⟨P,p,fn,w⟩,e⟩ := from_ranked E.zf (E.ordinal _) f s
    have g := E.rows_graph s p fn
    refine ⟨_,⟨S,G,P,g⟩,g.read_clubs ⟨_,p,fn,w⟩,(g.guesses_iff α).mp ?_⟩
    intro A D d i m l
    obtain ⟨z,q,k,C,r,b,u,v⟩ := h _ _ d _ m l
    have zs := (s z).mpr ((Jensen.Square.limit_iff (E.ordinal _) q).mpr k)
    exact ⟨z,q,k,C,r,(e z C).mpr ⟨zs,b⟩,u,v⟩
  rintro ⟨b,⟨S,F,P,g⟩,s,h⟩
  exact ⟨F,to_ranked E.zf (E.ordinal _) (E.ordinal _) g.limits (g.write_clubs s),
    (g.guesses_iff α).mpr h⟩

end Ordinals

end InfinitaryCombinatorics.Constructible
