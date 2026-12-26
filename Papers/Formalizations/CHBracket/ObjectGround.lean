import Formalizations.CHBracket.ObjectNegative
import Formalizations.CHBracket.Cover

/-!
# The quotient theorem as a consistency result

For the native quotient theorem one can take the two-valued algebra.
The same Boolean bridge is usable with a nontrivial forcing.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

open Set

theorem one_of_total {I : Type} {a : I → Prop} (t : (⨆ i, a i) = ⊤) : ∃ i, a i := by
  rw [iSup_Prop_eq] at t
  exact of_eq_true t

theorem no_enum {I J : Type} (size : #I < #J)
    {v : I → J → Prop} (h : PartitionName v) : (⨅ j, ⨆ i, v i j) = ⊥ := by
  choose f hf using fun i => one_of_total (h.1 i)
  apply propext
  refine iff_false_intro ?_
  simp only [iInf_Prop_eq,iSup_Prop_eq]
  intro all
  apply size.not_ge
  refine mk_le_of_surjective (f := f) fun j => ?_
  obtain ⟨i,hi⟩ := all j
  refine ⟨i,by_contra fun ne => ?_⟩
  exact (h.2 i (f i) j ne).le (show v i (f i) ∧ v i j from ⟨hf i,hi⟩)

theorem ground_continuum {κ : Cardinal.{0}} (cont : (𝔠 : Cardinal) = κ) :
    LongContinuumValue Prop κ := by
  have size : #κ.ord.ToType = #(ℕ → ℕ) := by
    rw [mk_ord_toType,mk_arrow,lift_id,mk_nat,aleph0_power_aleph0,cont]
  obtain ⟨e⟩ := Cardinal.eq.mp size
  refine ⟨fun _ lt _ hv => no_enum (mk_nat.trans_lt lt) hv,
    fun _ _ _ lt _ hv => no_enum lt hv,
    ⟨fun i => checkName Prop (e i),fun _ => check_partition _,?_⟩,
    {v | PartitionName v},?_,fun _ h => h,?_⟩
  · intro i j lt
    by_contra nz
    apply lt.ne'
    apply e.injective
    exact funext fun n => relationValue.decide (v := checkName Prop (e j) n)
      (w := checkName Prop (e i) n) (R := (· = ·)) nz (by simp [checkName])
        (by simp [checkName]) (iInf_le _ n)
  · refine (mk_subtype_le _).trans_eq ?_
    simp only [mk_arrow,mk_Prop,mk_nat,lift_id,two_power_aleph0,continuum_power_aleph0]
    exact cont
  intro v hv
  refine top_unique (le_iSup_of_le v (le_iSup_of_le hv (le_iInf fun n =>
    le_iInf fun a => le_iInf fun b => le_iInf fun ne => ?_)))
  rw [hv.2 n a b ne,compl_bot]

theorem ground_bracket {I : Type} (h : PairBracket I ℕ ℵ₁) : BooleanBracket I Prop := by
  intro v b nz
  choose f hf using fun i j => one_of_total (v.total i j)
  have unique (i j : I) (k : ℕ) (hk : v.cell i j k) : f i j = k := by
    by_contra ne
    exact (v.disjoint i j _ _ ne).le (show v.cell i j (f i j) ∧ v.cell i j k from ⟨hf i j,hk⟩)
  let c : PairColoring I ℕ := ⟨f,fun i j => unique i j _ (by rw [v.sym i j]; exact hf j i)⟩
  obtain ⟨s,hs,n,miss⟩ := h c
  obtain ⟨e⟩ := Cardinal.eq.mp (size_one.trans hs.symm)
  let g : OmegaOne → I := fun α => (e α).val
  have inj : Function.Injective g := Subtype.val_injective.comp e.injective
  have distinct (α β : OmegaOne) (ne : α ≠ β) (i : I) :
      checkName Prop g α i ⊓ checkName Prop g β i = ⊥ := by
    by_cases eq : g α = i
    · have diff : g β ≠ i := fun e => ne (inj (eq.trans e.symm))
      simp [checkName,diff]
    simp [checkName,eq]
  refine ⟨b,le_rfl,nz,⟨checkName Prop g,check_partition _,distinct⟩,n,?_⟩
  intro α β ne i j
  change b ⊓ checkName Prop g α i ⊓ checkName Prop g β j ⊓ v.cell i j n = ⊥
  by_cases eq : g α = i
  · subst i
    by_cases e' : g β = j
    · subst j
      have no : ¬ v.cell (g α) (g β) n := fun p => PairColoring.omits_iff.mp miss
        _ (e α).property _ (e β).property (inj.ne ne) (unique _ _ _ p)
      exact bot_unique (inf_le_right.trans (show v.cell (g α) (g β) n ≤ ⊥ from no))
    simp [checkName,e']
  simp [checkName,eq]

theorem quotient_consistent {Λ : Type} [LinearOrder Λ] [OrderBot Λ] [WellFoundedLT Λ]
    [Nontrivial Λ] {D : Λ → Type} [∀ i, Inhabited (D i)]
    {h : Measure OmegaTwo (Cubical.Full D)} (H : SmallComplete h)
    (cones : HasCones h) (unbd : UnboundedAt h) (upper : (𝔠 : Cardinal.{0}) ≤ Order.succ ℵ₁) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert missing ZFC) := by
  obtain ⟨cont,_,pr,_⟩ := Cubical.quotient_theorem H cones unbd upper
  exact missing_consistent (Order.lt_succ _) (ground_continuum cont)
    (fun U => U.next_card) (ground_bracket ((bracketArrow_iff size_two mk_nat).mp pr))

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
