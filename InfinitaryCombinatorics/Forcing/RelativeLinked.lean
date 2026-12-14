import InfinitaryCombinatorics.Forcing.ProductProjection

/-! Relative linkage over a projection. On each piece, compatibility
of images suffices for compatibility of conditions. This gives a
countable list of base names covering each digit of an upper name. -/
namespace InfinitaryCombinatorics.Forcing
open Set

variable {P Q X I : Type} [Preorder P] [Preorder Q] {π : Q → P}

def SigmaLinkedOver (π : Q → P) : Prop :=
  ∃ D : ℕ → Set Q, (∀ n, ∀ r ∈ D n, ∀ t ∈ D n, Compatible (π r) (π t) → Compatible r t) ∧
    ∀ r, ∃ n, r ∈ D n

theorem SigmaLinked.over_fst (h : SigmaLinked Q) : SigmaLinkedOver (Prod.fst : P × Q → P) := by
  obtain ⟨D,l,c⟩ := h
  refine ⟨fun n => Prod.snd ⁻¹' D n,?_,fun r => c r.2⟩
  intro n r hr t ht comp
  refine compatible_pair.mpr ⟨comp,?_⟩
  by_cases eq : r.2 = t.2
  · exact ⟨r.2,le_rfl,eq.le⟩
  exact l n hr ht eq

private theorem complete_disjoint {B : Type} [CompleteBooleanAlgebra B] [Nonempty X]
    (v : X → B) (dis : ∀ x y, x ≠ y → v x ⊓ v y = ⊥) :
    ∃ w : X → B, (⨆ x, w x) = ⊤ ∧ (∀ x y, x ≠ y → w x ⊓ w y = ⊥) ∧ v ≤ w := by
  let g (x) := v x ⊔ (⨆ y, v y)ᶜ
  have top : (⨆ x, g x) = ⊤ := by
    apply top_unique
    rw [← sup_compl_eq_top (x := ⨆ x, v x)]
    exact sup_le (iSup_le fun x => le_iSup_of_le x le_sup_left)
      (le_iSup_of_le (Classical.arbitrary X) le_sup_right)
  obtain ⟨w,l,t,d⟩ := refine_cover g top
  refine ⟨w,t,d,fun x => ?_⟩
  have eq : v x = ⨆ y, v x ⊓ w y := by rw [← inf_iSup_eq,t,inf_top_eq]
  refine eq.le.trans (iSup_le fun y => ?_)
  by_cases e : x = y
  · subst y
    exact inf_le_right
  have off : v x ⊓ (⨆ y, v y)ᶜ = ⊥ :=
    bot_unique ((inf_le_inf_right _ (le_iSup v x)).trans inf_compl_eq_bot.le)
  refine (inf_le_inf_left _ (l y)).trans ?_
  simp only [g,inf_sup_left,dis x y e,off,sup_bot_eq,bot_le]

theorem SigmaLinkedOver.read [Nonempty X] (linked : SigmaLinkedOver π)
    (proj : IsProjection π) {v : I → X → Completion Q} (hv : PartitionName v) :
    ∃ w : I × ℕ → X → Completion P, PartitionName w ∧
      ∀ i x, v i x ≤ proj.embed (⨆ n, w (i,n) x) := by
  obtain ⟨D,cmp,cover⟩ := linked
  let f (i : I) (n : ℕ) (x : X) :=
    ⨆ r : {r ∈ D n | cone r ≤ v i x}, cone (π r.val)
  have dis (i n x y) (ne : x ≠ y) : f i n x ⊓ f i n y = ⊥ := by
    by_contra nz
    obtain ⟨r,a⟩ := compatible_piece (v := fun r : {r ∈ D n | cone r ≤ v i x} =>
      cone (π r.val)) nz inf_le_left
    obtain ⟨s,b⟩ := compatible_piece (v := fun s : {s ∈ D n | cone s ≤ v i y} =>
      cone (π s.val)) a (inf_le_left.trans inf_le_right)
    have c : Compatible (π r.val) (π s.val) := cone_compat.mp fun eq =>
      b (bot_unique ((inf_le_inf inf_le_right le_rfl).trans_eq eq))
    exact cone_compat.mpr (cmp n _ r.property.1 _ s.property.1 c)
      (bot_unique ((inf_le_inf r.property.2 s.property.2).trans_eq (hv.2 i x y ne)))
  choose w total anti ext using fun i n => complete_disjoint (f i n) (dis i n)
  refine ⟨fun j => w j.1 j.2,⟨fun _ => total _ _,fun _ => anti _ _⟩,fun i x => ?_⟩
  apply Heyting.Regular.coe_le_coe.mp
  intro r hr
  obtain ⟨n,hn⟩ := cover r
  apply cone_le.mp
  apply proj.cone_embed.mpr
  exact le_iSup_of_le n (le_trans (le_iSup (fun r : {r ∈ D n | cone r ≤ v i x} =>
    cone (π r.val)) ⟨r,hn,cone_le.mpr hr⟩) (ext i n x))


end InfinitaryCombinatorics.Forcing
