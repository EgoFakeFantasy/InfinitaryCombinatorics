import InfinitaryCombinatorics.Forcing.BaireNames

/-! Galois–Tukey maps on valid names compare the full Boolean values.
Two reductions transfer both the witnesses and the obstructions for
exact relational characteristics. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type} [CompleteBooleanAlgebra B] {X Y A C U V : Type}
  {D : X → Prop} {E : Y → Prop} {F : A → Prop} {G : C → Prop}
  {H : U → Prop} {K : V → Prop}
  {R : X → Y → B} {S : A → C → B} {T : U → V → B} {κ : Cardinal}

def NameGT (D : X → Prop) (E : Y → Prop) (R : X → Y → B)
    (F : A → Prop) (G : C → Prop) (S : A → C → B) : Prop :=
  ∃ (f : X → A) (g : C → Y), (∀ x, D x → F (f x)) ∧
    (∀ c, G c → E (g c)) ∧ ∀ x, D x → ∀ c, G c → S (f x) c ≤ R x (g c)

theorem NameGT.refl : NameGT D E R D E R :=
  ⟨id,id,fun _ => id,fun _ => id,fun _ _ _ _ => le_rfl⟩

theorem NameGT.trans (l : NameGT D E R F G S) (r : NameGT F G S H K T) :
    NameGT D E R H K T := by
  obtain ⟨f,g,hf,hg,p⟩ := l
  obtain ⟨a,b,ha,hb,q⟩ := r
  exact ⟨a ∘ f,g ∘ b,fun x h => ha _ (hf x h),fun y h => hg _ (hb y h),
    fun x hx y hy => (q _ (hf _ hx) _ hy).trans (p _ hx _ (hb _ hy))⟩

theorem NameGT.dual (l : NameGT D E R F G S) :
    NameGT G F (fun c a => (S a c)ᶜ) E D (fun y x => (R x y)ᶜ) := by
  obtain ⟨f,g,hf,hg,p⟩ := l
  exact ⟨g,f,hg,hf,fun y hy x hx => compl_le_compl (p _ hx _ hy)⟩

theorem NameGT.bounding (l : NameGT D E R F G S) (r : NameGT F G S D E R)
    (v : BoundingValue D E R κ) : BoundingValue F G S κ := by
  obtain ⟨f,g,hf,hg,p⟩ := l
  obtain ⟨a,b,ha,hb,q⟩ := r
  obtain ⟨⟨s,size,ok,unb⟩,lo⟩ := v
  constructor
  · refine ⟨f '' s,mk_image_le.trans size,?_,fun c hc => bot_unique ?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact hf _ (ok x hx)
    refine le_trans ?_ (unb _ (hg _ hc)).le
    exact le_iInf fun x => le_iInf fun hx => (iInf_le_of_le (f x)
      (iInf_le _ (mem_image_of_mem f hx))).trans (p _ (ok _ hx) _ hc)
  intro J small u hu
  obtain ⟨y,hy,h⟩ := lo J small (a ∘ u) (fun j => ha _ (hu j))
  exact ⟨b y,hb _ hy,fun j => top_unique ((h j).ge.trans (q _ (hu j) _ hy))⟩

theorem NameGT.dominating (l : NameGT D E R F G S) (r : NameGT F G S D E R)
    (v : DominatingValue D E R κ) : DominatingValue F G S κ := by
  obtain ⟨f,g,hf,hg,p⟩ := l
  obtain ⟨a,b,ha,hb,q⟩ := r
  obtain ⟨⟨s,size,ok,dom⟩,lo⟩ := v
  constructor
  · refine ⟨b '' s,mk_image_le.trans size,?_,fun x hx => top_unique ?_⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact hb _ (ok y hy)
    exact (dom _ (ha _ hx)).ge.trans (iSup_le fun y => iSup_le fun hy =>
      le_iSup_of_le (b y) (le_iSup_of_le (mem_image_of_mem b hy) (q _ hx _ (ok _ hy))))
  intro J small u hu
  obtain ⟨x,hx,h⟩ := lo J small (g ∘ u) (fun j => hg _ (hu j))
  exact ⟨f x,hf _ hx,fun j => bot_unique ((p _ hx _ (hu j)).trans (h j).le)⟩


end InfinitaryCombinatorics.Forcing
