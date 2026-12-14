import InfinitaryCombinatorics.Forcing.OrderProjection
import InfinitaryCombinatorics.Forcing.RelativeBasis

/-! Products of preorders. Coordinate projections give independent
complete embeddings. The second factor supplies a relative dense basis. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {P Q : Type u} [Preorder P] [Preorder Q]

theorem compatible_pair {x y : P × Q} :
    Compatible x y ↔ Compatible x.1 y.1 ∧ Compatible x.2 y.2 := by
  constructor
  · rintro ⟨r,h,k⟩
    exact ⟨⟨r.1,h.1,k.1⟩,⟨r.2,h.2,k.2⟩⟩
  rintro ⟨⟨p,h,k⟩,⟨q,l,m⟩⟩
  exact ⟨(p,q),⟨h,l⟩,⟨k,m⟩⟩

theorem CCC.prod_knaster (c : CCC P) (k : Knaster Q) : CCC (P × Q) := by
  intro A anti
  have sub (S : Set Q) (linked : Linked S) :
      {x ∈ A | x.2 ∈ S}.Countable := by
    let T := {x ∈ A | x.2 ∈ S}
    have same (x y : P × Q) (hx : x ∈ T) (hy : y ∈ T)
        (h : Compatible x.1 y.1) : x = y := by
      by_contra ne
      apply anti hx.1 hy.1 ne
      refine compatible_pair.mpr ⟨h,?_⟩
      by_cases e : x.2 = y.2
      · exact ⟨x.2,le_rfl,e.le⟩
      exact linked hx.2 hy.2 e
    have cnt : (Prod.fst '' T).Countable := by
      apply c
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne cmp
      exact ne (congrArg Prod.fst (same _ _ hx hy cmp))
    exact MapsTo.countable_of_injOn (f := Prod.fst) (s := T)
      (fun _ h => mem_image_of_mem _ h) (fun x hx y hy e =>
        same x y hx hy ⟨x.1,le_rfl,e.le⟩) cnt
  by_cases h : (Prod.snd '' A).Countable
  · refine (h.biUnion (fun q _ => sub {q} (pairwise_singleton _ _))).mono ?_
    exact fun x hx => mem_biUnion (mem_image_of_mem _ hx) ⟨hx,rfl⟩
  obtain ⟨S,l,big,linked⟩ := k _ h
  apply False.elim
  apply big
  refine ((sub S linked).image Prod.snd).mono ?_
  intro q hq
  obtain ⟨x,hx,rfl⟩ := l hq
  exact ⟨x,⟨hx,hq⟩,rfl⟩

namespace Product

variable (P Q) [Nonempty P] [Nonempty Q]

omit [Nonempty P] in
theorem fst : IsProjection (Prod.fst : P × Q → P) where
  mono _ _ l := l.1
  dense p := ⟨(p,Classical.arbitrary Q),le_rfl⟩
  lift x p l := ⟨(p,x.2),⟨l,le_rfl⟩,le_rfl⟩

omit [Nonempty Q] in
theorem snd : IsProjection (Prod.snd : P × Q → Q) where
  mono _ _ l := l.2
  dense q := ⟨(Classical.arbitrary P,q),le_rfl⟩
  lift x q l := ⟨(x.1,q),⟨le_rfl,l⟩,le_rfl⟩

variable {P Q}

theorem rectangle (p : P) (q : Q) :
    (fst P Q).embed (cone p) ⊓ (snd P Q).embed (cone q) = cone (p,q) := by
  apply completion_ext
  intro x
  constructor
  · intro l
    have a : cone x.1 ≤ cone p := (fst P Q).cone_embed.mp (l.trans inf_le_left)
    have b : cone x.2 ≤ cone q := (snd P Q).cone_embed.mp (l.trans inf_le_right)
    refine cone_le_of_dense fun r hr => ?_
    have cmp : Compatible r (p,q) := by
      apply compatible_pair.mpr
      exact ⟨cone_compat.mp (fun e => cone_pos r.1 (bot_unique
        ((le_inf le_rfl ((cone_mono hr.1).trans a)).trans_eq e))),
        cone_compat.mp (fun e => cone_pos r.2 (bot_unique
        ((le_inf le_rfl ((cone_mono hr.2).trans b)).trans_eq e)))⟩
    obtain ⟨t,tr,tl⟩ := cmp
    exact ⟨t,tr,cone_mono tl⟩
  intro l
  exact l.trans (le_inf ((fst P Q).cone_embed.mpr le_rfl) ((snd P Q).cone_embed.mpr le_rfl))

theorem independent {a : Completion P} {b : Completion Q} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    (fst P Q).embed a ⊓ (snd P Q).embed b ≠ ⊥ := by
  obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 _ ha
  obtain ⟨_,⟨q,rfl⟩,r⟩ := cone_dense.2 _ hb
  have u : cone (p,q) ≤ (fst P Q).embed a := (fst P Q).cone_embed.mpr l
  have v : cone (p,q) ≤ (snd P Q).embed b := (snd P Q).cone_embed.mpr r
  exact fun e => cone_pos (p,q) (bot_unique ((le_inf u v).trans_eq e))

theorem basis {D : Set (Completion Q)} (dense : DenseBasis D) :
    DenseOver (fst P Q).embed ((snd P Q).embed '' D) := by
  intro b hb
  obtain ⟨_,⟨⟨p,q⟩,rfl⟩,l⟩ := cone_dense.2 _ hb
  obtain ⟨a,ha,u⟩ := dense.2 _ (cone_pos q)
  refine ⟨_,mem_image_of_mem _ ha,cone p,independent (cone_pos p) (dense.1 _ ha),?_⟩
  rw [← rectangle] at l
  exact (inf_le_inf_left _ (OrderHomClass.mono _ u)).trans l

theorem relative_good {P Q : Type} [Preorder P] [Preorder Q] [Nonempty P] [Nonempty Q]
    {D E : ℕ → Type} (R : ∀ n, D n → E n → Prop) {θ : Cardinal}
    {U : Set (Completion Q)} (dense : DenseBasis U) (small : #U < θ) :
    RelativeGood R θ (fst P Q).embed :=
  (basis dense).relative_good (mk_image_le.trans_lt small) R

end Product


end InfinitaryCombinatorics.Forcing
