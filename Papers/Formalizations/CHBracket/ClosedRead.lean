import Formalizations.CHBracket.ClosedRows
import InfinitaryCombinatorics.Forcing.Preservation
import InfinitaryCombinatorics.Forcing.BaireNames

/-!
# No new countable sequences over the right factor

Every countable sequence of names in the product agrees locally with
the image of one name from the right factor. Both the preservation
of ω₁ and the bound on real names follow from this.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Easton
open Set Cardinal Forcing Cubical
open scoped Classical
noncomputable section

variable {I A B Y : Type} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]

def along (e : CompleteLatticeHom A B) (w : I → Y → A) (i : I) (y : Y) := e (w i y)

theorem along_name (e : CompleteLatticeHom A B) {w : I → Y → A} (h : PartitionName w) :
    PartitionName (along e w) := by
  constructor
  · intro i
    rw [show (⨆ y, along e w i y) = e (⨆ y, w i y) from (map_iSup e (w i)).symm,h.1,map_top]
  intro i x y ne
  unfold along
  rw [← map_inf,h.2 i x y ne,map_bot]

theorem reverse_bound {v w : I → Y → B} {c : B} (h : PartitionName v) (k : PartitionName w)
    (inc : ∀ i y, c ⊓ v i y ≤ w i y) (i : I) (y : Y) : c ⊓ w i y ≤ v i y := by
  have le := congrArg (fun b => c ⊓ b ⊓ w i y) (h.1 i)
  simp only [inf_top_eq,inf_iSup_eq,iSup_inf_eq] at le
  rw [← le]
  refine iSup_le fun z => ?_
  by_cases e : z = y
  · subst z
    exact inf_le_of_left_le inf_le_right
  exact (inf_le_inf_right _ (inc i z)).trans ((k.2 i z y e).le.trans bot_le)

variable {Q : Type} [Preorder Q] [Nonempty Q]

abbrev left (Q : Type) [Preorder Q] [Nonempty Q] := (Product.fst Closed Q).embed
abbrev right (Q : Type) [Preorder Q] := (Product.snd Closed Q).embed

theorem section_le (p : Closed) (b : Completion (Closed × Q)) :
    left Q (cone p) ⊓ right Q (sectionAt p b) ≤ b := by
  simp only [sectionAt,certified,map_iSup,inf_iSup_eq]
  refine iSup_le fun q => iSup_le fun h => ?_
  exact (Product.rectangle p q).le.trans h

theorem capture (cc : CCC Q) (p : Closed) {v : ℕ → Y → Completion (Closed × Q)}
    (h : PartitionName v) :
    ∃ r ≤ p, ∃ w : ℕ → Y → Completion Q, PartitionName w ∧
      ∀ n y, left Q (cone r) ⊓ v n y ≤ right Q (w n y) := by
  obtain ⟨r,k,hw⟩ := read_rows cc p h
  exact ⟨r,k,_,hw,reverse_bound (along_name (right Q) hw) h (fun _ _ => section_le r _)⟩

theorem no_enum (cc : CCC Q) (big : ℵ₀ < #Y) {v : ℕ → Y → Completion (Closed × Q)}
    (h : PartitionName v) : (⨅ y, ⨆ n, v n y) = ⊥ := by
  refine cone_dense.detect ?_
  rintro _ ⟨⟨p,q⟩,rfl⟩ s
  obtain ⟨r,k,w,hw,inc⟩ := capture cc p h
  have no := cc.completion.noCollapse isRegular_aleph_one (aleph_one_le_iff.mpr big)
    (mk_nat.trans_lt big) hw
  have l : cone (r,q) ≤ left Q (cone r) := (Product.fst Closed Q).cone_embed.mpr le_rfl
  have u := (cone_mono (show (r,q) ≤ (p,q) from ⟨k,le_rfl⟩)).trans s
  apply cone_pos (r,q)
  apply bot_unique
  rw [← map_bot (right Q),← no,map_iInf]
  refine le_iInf fun y => ?_
  rw [map_iSup]
  refine (le_inf l (u.trans (iInf_le _ y))).trans ?_
  rw [inf_iSup_eq]
  exact iSup_mono fun n => inc n y

theorem reals (cc : CCC Q) {κ : Cardinal.{0}}
    (bound : #{w : ℕ → ℕ → Completion Q | PartitionName w} ≤ κ) :
    ∃ F : Set (ℕ → ℕ → Completion (Closed × Q)), #F ≤ κ ∧
      (∀ y ∈ F, PartitionName y) ∧
      ∀ x, PartitionName x → (⨆ y ∈ F, ⨅ n, relationValue (· = ·) (x n) (y n)) = ⊤ := by
  let F := along (right Q) '' {w : ℕ → ℕ → Completion Q | PartitionName w}
  refine ⟨F,mk_image_le.trans bound,forall_mem_image.mpr (fun _ h => along_name _ h),?_⟩
  intro v hv
  refine top_unique (order_on_cones fun s _ => cone_le_of_dense fun t _ => ?_)
  obtain ⟨r,k,w,hw,inc⟩ := capture cc t.1 hv
  have l : cone (r,t.2) ≤ left Q (cone r) := (Product.fst Closed Q).cone_embed.mpr le_rfl
  have mem : along (right Q) w ∈ F := mem_image_of_mem _ hw
  refine ⟨(r,t.2),⟨k,le_rfl⟩,le_iSup_of_le _ (le_iSup_of_le mem (le_iInf fun n =>
    le_iInf fun x => le_iInf fun y => le_iInf fun ne => ?_))⟩
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  rw [← inf_assoc]
  exact (inf_le_inf_right _ ((inf_le_inf_right _ l).trans (inc n x))).trans_eq
    ((along_name (right Q) hw).2 n x y ne)

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Easton
