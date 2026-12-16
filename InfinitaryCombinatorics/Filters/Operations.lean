import InfinitaryCombinatorics.Filters.Points
import InfinitaryCombinatorics.MAD.Ideal

/-! Operations on ideals. Restrictions and Fubini sums reuse the PCF
operations, including their behavior off the support. -/
namespace InfinitaryCombinatorics.SetIdeal
open Set
universe u
variable {X Y Z : Type u}
variable (J : SetIdeal X) (K : SetIdeal Y)

def orthogonal : SetIdeal X where
  Small s := ∀ a : Set X, J.Small (· ∈ a) → ({x | s x} ∩ a).Finite
  empty_small := fun _ _ => finite_empty.subset (fun _ h => h.1)
  subset_small hs h := fun a ha => (hs a ha).subset fun x e => ⟨h x e.1,e.2⟩
  union_small hs ht := fun a ha => ((hs a ha).union (ht a ha)).subset fun _ e =>
    e.1.elim (fun h => Or.inl ⟨h,e.2⟩) (fun h => Or.inr ⟨h,e.2⟩)

theorem orthogonal_small (s : Set X) :
    (orthogonal J).Small (· ∈ s) ↔ s ∈ MADTheory.Orthogonal {a : Set X | J.Small (· ∈ a)} := Iff.rfl

theorem tall_iff_orthogonal : Tall J ↔
    ∀ s : Set X, (orthogonal J).Small (· ∈ s) → s.Finite := by
  constructor
  · intro h s hs
    by_contra hi
    obtain ⟨t,ht,hit,hj⟩ := h s hi
    exact hit ((hs t hj).subset fun _ e => ⟨ht e,e⟩)
  · intro h s hs
    by_contra hn
    apply hs (h s ?_)
    intro a ha
    by_contra hi
    exact hn ⟨s ∩ a,inter_subset_left,hi,J.subset_small ha (fun _ e => e.2)⟩

theorem frechet_iff_double : Frechet J ↔ orthogonal (orthogonal J) = J := by
  constructor
  · intro h
    apply PcfProject.Ideal.ext
    intro s
    constructor
    · intro hs
      by_contra hp
      obtain ⟨t,ht,hi,ho⟩ := h {x | s x} hp
      exact hi ((hs t ho).subset fun _ e => ⟨ht e,e⟩)
    · intro hs a ha
      exact (ha _ hs).subset fun _ e => ⟨e.2,e.1⟩
  · intro h s hp
    have hn : ¬ (orthogonal (orthogonal J)).Small (· ∈ s) := by rw [h]; exact hp
    by_contra he
    apply hn
    intro a ha
    by_contra hi
    exact he ⟨s ∩ a,inter_subset_left,hi,fun b hb =>
      (ha b hb).subset fun _ e => ⟨e.1.2,e.2⟩⟩

def NowhereTall := ∀ s : Set X, Positive J s → ¬ Tall (J.localize (· ∈ s))

theorem frechet_iff_nowhere : Frechet J ↔ NowhereTall J := by
  constructor
  · intro h s hp ht
    obtain ⟨t,hsub,hi,ho⟩ := h s hp
    obtain ⟨a,ha,hai,hj⟩ := ht t hi
    have he : J.Small (· ∈ a) := J.subset_small hj (fun _ hx => ⟨hx,hsub (ha hx)⟩)
    exact hai ((ho a he).subset fun _ e => ⟨ha e,e⟩)
  · intro h s hp
    have hn := h s hp
    rw [tall_iff_orthogonal] at hn
    push Not at hn
    obtain ⟨t,ho,hi⟩ := hn
    have hf : (t ∩ sᶜ).Finite := ho sᶜ
      (J.subset_small J.empty_small (fun _ e => e.1 e.2))
    refine ⟨t ∩ s,inter_subset_right,(hi.diff hf).mono ?_,fun a ha => ?_⟩
    · exact fun _ e => ⟨e.1,by by_contra hn; exact e.2 ⟨e.1,hn⟩⟩
    · exact (ho a (J.subset_small ha fun _ e => e.1)).subset fun _ e => ⟨e.1.1,e.2⟩

def directSum : SetIdeal (X ⊕ Y) where
  Small s := J.Small (s ∘ Sum.inl) ∧ K.Small (s ∘ Sum.inr)
  empty_small := ⟨J.empty_small,K.empty_small⟩
  subset_small hs h := ⟨J.subset_small hs.1 (fun x => h (.inl x)),
    K.subset_small hs.2 (fun y => h (.inr y))⟩
  union_small hs ht := ⟨J.union_small hs.1 ht.1,K.union_small hs.2 ht.2⟩

theorem directSum_proper : (directSum J K).IsProper ↔ J.IsProper ∨ K.IsProper := by
  change ¬ (J.Small (fun _ => True) ∧ K.Small (fun _ => True)) ↔
    ¬ J.Small (fun _ => True) ∨ ¬ K.Small (fun _ => True)
  tauto

theorem PIdeal.directSum_closed (hj : PIdeal J) (hk : PIdeal K) :
    PIdeal (directSum J K) := by
  intro s hs
  obtain ⟨a,ha,he⟩ := hj (fun i => Sum.inl ⁻¹' s i) (fun i => (hs i).1)
  obtain ⟨b,hb,hd⟩ := hk (fun i => Sum.inr ⁻¹' s i) (fun i => (hs i).2)
  let d : Set (X ⊕ Y) := {z | Sum.elim (· ∈ a) (· ∈ b) z}
  refine ⟨d,⟨ha,hb⟩,fun i => ?_⟩
  apply (((he i).image (Sum.inl : X → X ⊕ Y)).union ((hd i).image Sum.inr)).subset
  rintro (x|y) e
  · exact Or.inl ⟨x,e,rfl⟩
  · exact Or.inr ⟨y,e,rfl⟩

def fubiniSum (D : X → SetIdeal Y) : SetIdeal (X × Y) :=
  J.fubini (fun x => (D x).pushforward (Prod.mk x))

theorem fubiniSum_small (D : X → SetIdeal Y) (s : Set (X × Y)) :
    (fubiniSum J D).Small (· ∈ s) ↔ J.Small (· ∈ {x | Positive (D x) {y | (x,y) ∈ s}}) := Iff.rfl

theorem fubiniSum_const : fubiniSum J (fun _ => K) = product J K := rfl

theorem fubiniSum_ultra (D : X → SetIdeal Y) (hj : J.IsUltrafilterDual)
    (hd : ∀ x, (D x).IsUltrafilterDual) : (fubiniSum J D).IsUltrafilterDual :=
  hj.fubini _ (fun x => (hd x).pushforward (Prod.mk x))

theorem fubiniSum_first (D : X → SetIdeal Y) (hd : ∀ x, (D x).IsProper) :
    (fubiniSum J D).pushforward Prod.fst = J := by
  apply PcfProject.Ideal.ext
  intro s
  have e : (fun x => ¬ (D x).Small (fun _ => s x)) = s := by
    funext x
    exact propext ⟨fun hn => by
      by_contra h
      exact hn ((D x).subset_small (D x).empty_small (fun _ hx => h hx)),
      fun h hn => hd x ((D x).subset_small hn (fun _ _ => h))⟩
  exact iff_of_eq (congrArg J.Small e)

theorem product_second (hj : J.IsProper) :
    (product J K).pushforward Prod.snd = K := by
  apply PcfProject.Ideal.ext
  intro s
  exact ⟨fun h => by
    by_contra hn
    exact hj (J.subset_small (show J.Small (fun _ => ¬ K.Small s) from h) (fun _ _ => hn)),
    fun h => J.eventually_of_forall (fun _ => h)⟩

theorem product_assoc (L : SetIdeal Z) :
    (product (product J K) L).pushforward (Equiv.prodAssoc X Y Z) =
      product J (product K L) := rfl

end InfinitaryCombinatorics.SetIdeal
