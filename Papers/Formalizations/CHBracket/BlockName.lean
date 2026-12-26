import Formalizations.CHBracket.Block
import Formalizations.CHBracket.BooleanBracket

/-!
# Turning mixtures below one cone into a total name

Outside the working cone the sequence is a fixed ground injection.
On the cone its entries are exactly the values of the block pieces.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Block
variable {Q T I : Type} [Preorder Q] {a : Q} {b : T → Q}
  (W : OmegaOne → Block a b) (f : T → I) (e : OmegaOne ↪ I)

def cell (α : OmegaOne) (i : I) : Completion Q :=
  (⨆ t : (W α).parts, ⨆ _ : f t.val = i, cone (b t.val)) ⊔
    (⨆ _ : e α = i, (cone a)ᶜ)

theorem total (α : OmegaOne) : (⨆ i, cell W f e α i) = ⊤ := by
  refine top_unique ((sup_compl_eq_top (x := cone a)).ge.trans (sup_le ?_ ?_))
  · refine (W α).cover_cone.trans (iSup_le fun t => le_iSup_of_le (f t.val) ?_)
    exact le_sup_of_le_left (le_iSup_of_le t (le_iSup_of_le rfl le_rfl))
  exact le_iSup_of_le (e α) (le_sup_of_le_right (le_iSup_of_le rfl le_rfl))

theorem compare (α β : OmegaOne) (i j : I) {c : Completion Q}
    (onCone : ∀ x ∈ (W α).parts, ∀ y ∈ (W β).parts, f x = i → f y = j →
      Compatible (b x) (b y) → cone (b x) ⊓ cone (b y) ≤ c)
    (offCone : e α = i → e β = j → (cone a)ᶜ ≤ c) :
    cell W f e α i ⊓ cell W f e β j ≤ c := by
  rw [cell,cell,inf_sup_right,inf_sup_left,inf_sup_left]
  refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
  · simp only [iSup_inf_eq,inf_iSup_eq,iSup_le_iff]
    intro y hy x hx
    by_cases co : Compatible (b x.val) (b y.val)
    · exact onCone _ x.property _ y.property hx hy co
    exact (not_ne_iff.mp (mt cone_compat.mp co)).le.trans bot_le
  · simp only [iSup_inf_eq,inf_iSup_eq,iSup_le_iff]
    exact fun _ x _ => (inf_le_inf_right _ (cone_mono ((W α).sub _ x.property))).trans
      inf_compl_eq_bot.le |>.trans bot_le
  · simp only [iSup_inf_eq,inf_iSup_eq,iSup_le_iff]
    exact fun y _ _ => (inf_le_inf_left _ (cone_mono ((W β).sub _ y.property))).trans
      compl_inf_eq_bot.le |>.trans bot_le
  simp only [iSup_inf_eq,inf_iSup_eq,iSup_le_iff,inf_idem]
  exact fun h k => offCone k h

theorem partition : PartitionName (cell W f e) := by
  refine ⟨total W f e,fun α i j ne => bot_unique (compare W f e α α i j ?_ ?_)⟩
  · intro x m y n u v co
    exact (ne (u.symm.trans ((congrArg f ((W α).unique _ m _ n co)).trans v))).elim
  exact fun u v => (ne (u.symm.trans v)).elim

def Distinct := ∀ α β, α < β → ∀ x ∈ (W α).parts, ∀ y ∈ (W β).parts,
  Compatible (b x) (b y) → f x ≠ f y

def selection (dist : Distinct W f) : SelectionName I (Completion Q) where
  cell := cell W f e
  valid := partition W f e
  distinct := by
    intro α β ne i
    apply bot_unique
    refine compare W f e α β i i ?_ (fun h k => (ne (e.injective (h.trans k.symm))).elim)
    intro x m y n u v co
    rcases ne.lt_or_gt with l|l
    · exact (dist _ _ l _ m _ n co (u.trans v.symm)).elim
    obtain ⟨d,r,s⟩ := co
    exact (dist _ _ l _ n _ m ⟨d,s,r⟩ (v.trans u.symm)).elim

theorem below (dist : Distinct W f) (α β : OmegaOne) (i j : I) {c : Completion Q}
    (h : ∀ x ∈ (W α).parts, ∀ y ∈ (W β).parts, f x = i → f y = j →
      Compatible (b x) (b y) → cone (b x) ⊓ cone (b y) ≤ c) :
    cone a ⊓ (selection W f e dist).cell α i ⊓ (selection W f e dist).cell β j ≤ c := by
  rw [inf_assoc]
  have sub : cell W f e α i ⊓ cell W f e β j ≤ c ⊔ (cone a)ᶜ :=
    compare W f e α β i j (fun x m y n u v k => (h x m y n u v k).trans le_sup_left)
      (fun _ _ => le_sup_right)
  refine (inf_le_inf_left (cone a) sub).trans ?_
  rw [inf_sup_left,inf_compl_eq_bot,sup_bot_eq]
  exact inf_le_right

end Block

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
