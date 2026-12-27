import Formalizations.CHBracket.TwoPalette

/-!
# The two-colour constraint on a set of mixed vertices

To pass from the bound on two ground cells to the internal universal
quantifiers we first prove a Boolean inequality, then use the reading
of quantifiers over a family. A point need not select any ground cell
of an infinite partition.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

variable {B : Type} [CompleteBooleanAlgebra B] {I : Type}

def allowed (R a b x y : Name B) : B :=
  (Name.eqv x y)ᶜ ⇨ (onEdge R x y a ⊔ onEdge R x y b)

def allowedAt (U : Point B) (R a b : Name B) (x y : U.model.Domain) : Prop :=
  x ≠ y → Edge_d U.pairs (U.proj R) x y (U.proj a) ∨ Edge_d U.pairs (U.proj R) x y (U.proj b)

theorem readAllowed (R a b x y : Name B) : Boolean.Reads (allowed R a b x y)
    (fun U => allowedAt U R a b (U.proj x) (U.proj y)) := by
  intro U
  rw [allowed,U.imp,U.compl,← U.eq,U.sup,edge_read _ _ _ _ U,edge_read _ _ _ _ U]
  rfl

theorem readCovered (g : OmegaOne → Name B) (R a b : Name B) :
    Boolean.Reads (⨅ α, ⨅ β, allowed R a b (g α) (g β))
      (fun U => Covered_d U.pairs (U.proj R) (U.proj (family g)) (U.proj a) (U.proj b)) := by
  refine Reads.allOf g (p := fun x => ⨅ β, allowed R a b x (g β))
    (R := fun U x => ∀ y, U.model.mem y (U.proj (family g)) → allowedAt U R a b x y)
    (fun x => ?_)
  exact Reads.allOf g (p := allowed R a b x) (R := fun U => allowedAt U R a b (U.proj x))
    (readAllowed _ _ _ _)

theorem covered (v : I → Name B) (w : SelectionName I B) {R : Name B} {a b : ℕ}
    {d e : B} (le : d ≤ e)
    (two : ∀ α β, α ≠ β → ∀ i j, d ⊓ w.cell α i ⊓ w.cell β j ≤
      filled v R e i j a ⊔ filled v R e i j b)
    (U : Point B) (hd : U.holds d) : Covered_d U.pairs (U.proj R)
      (U.proj (family (picked v w))) (U.proj (num a)) (U.proj (num b)) := by
  refine (readCovered _ _ _ _ U).mp (U.mono hd (le_iInf fun α => le_iInf fun β => ?_))
  apply le_of_points
  intro V h
  by_contra bad
  have lit := (V.inf _ _).mpr ⟨h,(V.compl _).mpr bad⟩
  obtain ⟨i,j,t⟩ := refine_two w α β (fun e => V.bot (e ▸ lit))
  obtain ⟨L,hl⟩ := Point.exists_point t
  rw [L.inf,L.inf,L.inf,L.compl,readAllowed _ _ _ _ _ L] at hl
  obtain ⟨⟨⟨d₀,no⟩,p⟩,q⟩ := hl
  apply no
  intro ne
  have hne : α ≠ β := fun r => ne (congrArg (fun γ => L.proj (picked v w γ)) r)
  have z := L.mono ((L.inf _ _).mpr ⟨(L.inf _ _).mpr ⟨d₀,p⟩,q⟩) (two α β hne i j)
  rw [L.sup,filled_read,filled_read] at z
  rw [← picked_eq v w L p,← picked_eq v w L q]
  have he := L.mono d₀ le
  rcases z with (⟨_,z⟩|⟨_,z⟩)|(⟨_,z⟩|⟨_,z⟩)
  · exact .inl z
  · exact (z he).elim
  · exact .inr z
  · exact (z he).elim

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
