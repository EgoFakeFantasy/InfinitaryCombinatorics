import Formalizations.CHBracket.ObjectRead

/-!
# Internal sets of size ℵ₁ named by disjoint rows

Two selections are compared by refining to a ground cell twice. This
argument also works at non-principal Boolean points where neither row
need have a ground value.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

variable {B : Type} [CompleteBooleanAlgebra B] {I : Type}

variable (a : I → Name B) (w : SelectionName I B)

def picked (α : OmegaOne) := Name.mix a (w.cell α)

theorem refine_two (α β : OmegaOne) {b : B} (nz : b ≠ ⊥) :
    ∃ i j, b ⊓ w.cell α i ⊓ w.cell β j ≠ ⊥ := by
  obtain ⟨i,hi⟩ := compatible_piece nz (le_top.trans_eq (w.valid.1 α).symm)
  exact ⟨i,compatible_piece hi (le_top.trans_eq (w.valid.1 β).symm)⟩

theorem picked_eq (V : Point B) {α : OmegaOne} {i : I} (h : V.holds (w.cell α i)) :
    V.proj (a i) = V.proj (picked a w α) :=
  (V.eq _ _).mpr (V.mono h (Name.mix_eq a _ (w.valid.2 α) i))

theorem picked_sep (sep : Separated a) : Separated (picked a w) := by
  intro U α β eq
  by_contra ne
  have nz : Name.eqv (picked a w α) (picked a w β) ≠ ⊥ := by
    intro e
    exact U.bot (e ▸ (U.eq _ _).mp eq)
  obtain ⟨i,j,hij⟩ := refine_two w α β nz
  obtain ⟨V,h⟩ := Point.exists_point hij
  rw [V.inf,V.inf,← V.eq] at h
  have e := sep V ((picked_eq a w V h.1.2).trans (h.1.1.trans (picked_eq a w V h.2).symm))
  subst j
  exact hij (by rw [inf_assoc,w.distinct α β ne,inf_bot_eq])

theorem picked_sub (U : Point B) :
    U.model.MemberSubset (U.proj (family (picked a w))) (U.proj (family a)) := by
  apply (Reads.allOf (picked a w) (p := fun x => Name.mem x (family a))
    (R := fun V x => V.model.mem x (V.proj (family a))) (fun x => Reads.mem x _) U).mp
  refine U.mono U.top (le_iInf fun α => ?_)
  rw [mem_family,← w.valid.1 α]
  refine iSup_mono fun i => ?_
  rw [Name.symm]
  exact Name.mix_eq a _ (w.valid.2 α) i

theorem picked_size (sep : Separated a) (U : Point B) :
    U.model.Equinumerous U.pairs (U.proj (ordName (ℵ₁ : Cardinal).ord))
      (U.proj (family (picked a w))) := by
  rw [ord_family]
  exact U.bijective_family _ _ (separated_ord _) (picked_sep a w sep)

theorem hit_family (R n : Name B) (g : OmegaOne → Name B) :
    Boolean.Reads (⨆ α, ⨆ β, (Name.eqv (g α) (g β))ᶜ ⊓ onEdge R (g α) (g β) n)
    (fun U => Hit_d U.pairs (U.proj R) (U.proj (family g)) (U.proj n)) := by
  refine Reads.someOf g (p := fun x => ⨆ β, (Name.eqv x (g β))ᶜ ⊓ onEdge R x (g β) n)
    (R := fun U x => ∃ y, U.model.mem y (U.proj (family g)) ∧ x ≠ y ∧
      Edge_d U.pairs (U.proj R) x y (U.proj n)) (fun x => ?_)
  exact Reads.someOf g (p := fun y => (Name.eqv x y)ᶜ ⊓ onEdge R x y n)
    (R := fun U y => U.proj x ≠ y ∧ Edge_d U.pairs (U.proj R) (U.proj x) y (U.proj n))
    (fun y => (eq_read x y).neg.conj (edge_read _ _ _ _))

theorem missed {R : Name B} {b d : B} {n : ℕ} (nz : d ≠ ⊥) (db : d ≤ b)
    (avoid : ∀ α β, α ≠ β → ∀ i j, d ⊓ w.cell α i ⊓ w.cell β j ⊓ filled a R b i j n = ⊥)
    (hit : ∀ U : Point B, U.holds d → Hit_d U.pairs (U.proj R)
      (U.proj (family (picked a w))) (U.proj (num n))) : False := by
  obtain ⟨α,ha⟩ := compatible_piece nz (le_of_points fun U h =>
    (hit_family R (num n) (picked a w) U).mpr (hit U h))
  obtain ⟨β,hb⟩ := compatible_piece ha inf_le_right
  obtain ⟨i,j,hij⟩ := refine_two w α β hb
  obtain ⟨U,h⟩ := Point.exists_point hij
  rw [U.inf,U.inf,U.inf,U.inf,U.inf,U.compl,← U.eq,edge_read] at h
  obtain ⟨⟨⟨⟨hd,_⟩,hne,edge⟩,hi⟩,hj⟩ := h
  have ne : α ≠ β := fun l => hne (congrArg (fun γ => U.proj (picked a w γ)) l)
  have he : U.holds (filled a R b i j n) := by
    refine (filled_read _ _ _ _ _ _ _).mpr (.inl ⟨U.mono hd db,?_⟩)
    rwa [picked_eq a w U hi,picked_eq a w U hj]
  have hh := (U.inf _ _).mpr ⟨(U.inf _ _).mpr ⟨(U.inf _ _).mpr ⟨hd,hi⟩,hj⟩,he⟩
  exact U.bot (avoid α β ne i j ▸ hh)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
