import Formalizations.CHBracket.ObjectEdges

/-!
# Totality, symmetry, uniqueness and edge hits at Boolean points

The bounded-quantifier rule accounts for mixed natural numbers and
mixed vertices in every quotient of the Boolean-valued model.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

variable {B : Type} [CompleteBooleanAlgebra B] {I : Type}

theorem paints {a : I → Name B} (sep : Separated a)
    (v : I → I → ℕ → B) (total : ∀ i j, (⨆ n, v i j n) = ⊤)
    (sym : ∀ i j, v i j = v j i)
    (disj : ∀ i j n m, n ≠ m → v i j n ⊓ v i j m = ⊥) (U : Point B) :
    Paint_d U.pairs (U.proj naturals) (U.proj (family a)) (U.proj (table a v)) := by
  apply (paint_read a _ U).mp
  apply U.mono U.top
  refine le_iInf fun i => le_iInf fun j => ?_
  rw [colorAt]
  simp only [table_edge sep,total]
  refine le_inf (le_inf le_rfl (le_iInf fun n => le_himp_iff.mpr ?_))
    (le_iInf fun n => le_iInf fun m => le_himp_iff.mpr (le_himp_iff.mpr ?_))
  · rw [sym i j]
    exact inf_le_right
  by_cases e : n = m
  · subst m
    rw [Name.refl]
    exact le_top
  exact (inf_le_inf_right _ inf_le_right).trans ((disj i j n m e).le.trans bot_le)

def occurrence (R A n : Name B) : B :=
  ⨆ x : Name B, Name.mem x A ⊓
    ⨆ y : Name B, Name.mem y A ⊓ (Name.eqv x y)ᶜ ⊓ onEdge R x y n

theorem occurs (R A n : Name B) :
    Boolean.Reads (occurrence R A n) (fun U => Hit_d U.pairs (U.proj R) (U.proj A) (U.proj n)) := by
  refine Reads.ex
    (p := fun x => Name.mem x A ⊓ ⨆ y, Name.mem y A ⊓ (Name.eqv x y)ᶜ ⊓ onEdge R x y n)
    (R := fun U x => U.model.mem x (U.proj A) ∧
      ∃ y, U.model.mem y (U.proj A) ∧ x ≠ y ∧ Edge_d U.pairs (U.proj R) x y (U.proj n))
    (fun x => (Reads.mem x A).conj ?_)
  refine Reads.ex (p := fun y => Name.mem y A ⊓ (Name.eqv x y)ᶜ ⊓ onEdge R x y n)
    (R := fun U y => U.model.mem y (U.proj A) ∧ U.proj x ≠ y ∧
      Edge_d U.pairs (U.proj R) (U.proj x) y (U.proj n)) ?_
  intro y
  rw [inf_assoc]
  exact (Reads.mem _ _).conj ((eq_read x y).neg.conj (edge_read _ _ _ _))

theorem all_hits (R A : Name B) :
    Boolean.Reads (⨅ n, occurrence R A (num n)) (fun U =>
      ∀ n, U.model.mem n (U.proj naturals) → Hit_d U.pairs (U.proj R) (U.proj A) n) :=
  Reads.allOf num (p := occurrence R A)
    (R := fun U n => Hit_d U.pairs (U.proj R) (U.proj A) n) (occurs _ _)

/-- A hit may be certified by ordinary indices, even though the bounded
quantifiers range over all internal vertices. -/
theorem hit_le {a : I → Name B} (sep : Separated a) (v : I → I → ℕ → B)
    (A : Name B) (n : ℕ) (i j : I) (ne : i ≠ j) :
    Name.mem (a i) A ⊓ Name.mem (a j) A ⊓ v i j n ≤ occurrence (table a v) A (num n) := by
  refine le_iSup_of_le (a i) (le_inf (inf_le_left.trans inf_le_left)
    (le_iSup_of_le (a j) ?_))
  rw [table_edge sep,name_ne sep ne,compl_bot,inf_top_eq]
  exact inf_le_inf_right _ inf_le_right

theorem in_countable (U : Point B) (a : I → Name B) (A : Name B)
    (sub : U.model.MemberSubset (U.proj A) (U.proj (family a)))
    (S : Set I) (small : S.Countable) (b : B) (hb : U.holds b)
    (restricts : ∀ i, b ⊓ Name.mem (a i) A ≠ ⊥ → i ∈ S) :
    U.model.CardinalLessOrEqual U.pairs (U.proj A) (U.proj naturals) := by
  let g (i : S) := a i.val
  have inc : U.model.MemberSubset (U.proj A) (U.proj (family g)) := by
    have r := Reads.allOf a (p := fun t => Name.mem t A ⇨ Name.mem t (family g))
      (R := fun V t => V.model.mem t (V.proj A) → V.model.mem t (V.proj (family g)))
      (fun t => (Reads.mem t A).imp (Reads.mem t (family g)))
    have low : b ≤ ⨅ i, Name.mem (a i) A ⇨ Name.mem (a i) (family g) := by
      refine le_iInf fun i => le_himp_iff.mpr ?_
      by_cases h : b ⊓ Name.mem (a i) A = ⊥
      · exact h.le.trans bot_le
      rw [mem_family]
      exact le_iSup_of_le (⟨i,restricts i h⟩ : S) (by simp [g])
    exact fun x hx => (r U).mp (U.mono hb low) x (sub _ hx) hx
  have zf := ZFC.models_zf_l U.models_zfc
  obtain ⟨_,inj⟩ := ZF.exists_inclusionInjection zf U.pairs inc
  obtain ⟨_,cnt⟩ := U.family_le_ordinal g num (U.omega_name.isOrdinal (ZF.modelsKP zf))
    (fun V => V.num_injective) ((le_aleph0_iff_set_countable.mpr small).trans_eq mk_nat.symm)
  exact ZF.exists_compositionInjection zf U.pairs inj cnt

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
