import InfinitaryCombinatorics.PCF.ClubGuess

/-!
# Engelking–Karłowicz extension colours

Abraham–Magidor, Cardinal Arithmetic, Theorem 8.29 and the
common-support coding used in Lemma 8.26. The code of an indexed
row fixes the common values even when the row has repetitions.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u
variable {X T Y : Type u} {μ θ : Cardinal.{u}}

/-- All partial colourings with at most θ arguments extend to a member
of one family of μ total colourings. No regularity is needed. -/
theorem engelking_karlowicz (hm : ℵ₀ ≤ μ) (he : μ ^ θ = μ) (hx : #X ≤ 2 ^ μ) :
    ∃ w : Point μ → X → Point μ, ∀ A : Set X, #A ≤ θ → ∀ f : A → Point μ,
      ∃ i, ∀ a : A, w i a = f a := by
  classical
  obtain ⟨d⟩ : Nonempty (Point μ) := mk_ne_zero_iff.mp
    (by rw [mk_ord_toType]; exact (aleph0_pos.trans_le hm).ne')
  obtain ⟨code⟩ : Nonempty (X ↪ Set (Point μ)) := by
    change #X ≤ #(Set (Point μ))
    rwa [mk_set,mk_ord_toType]
  let U := Point θ × Point θ
  let Key := (U → Point μ) × (Point θ → Set U) × (Point θ → Point μ)
  have ht : 2 ≤ μ := (show (2 : Cardinal.{u}) < ℵ₀ by simp).le.trans hm
  have hu : #U = θ * θ := by rw [mk_prod,Cardinal.lift_id,mk_ord_toType]
  have hu' : μ ^ #U = μ := by rw [hu,power_mul,he,he]
  have htag : #(Set U) ≤ μ := mk_set.trans_le ((power_le_power_right ht).trans_eq hu')
  have hkey : #Key ≤ #(Point μ) := by
    dsimp only [Key]
    rw [mk_prod,mk_prod,mk_arrow,mk_arrow,mk_arrow]
    simp only [Cardinal.lift_id,mk_ord_toType,hu',he]
    exact (mul_le_mul' le_rfl ((mul_le_mul' (power_le_power_right htag) le_rfl).trans_eq
      (by rw [he,mul_eq_self hm]))).trans_eq (mul_eq_self hm)
  obtain ⟨e⟩ := hkey
  let sig (u : U → Point μ) (x : X) := u ⁻¹' code x
  let r (k : Key) (x : X) := Function.extend k.2.1 k.2.2 (fun _ => d) (sig k.1 x)
  let w := Function.extend e r (fun _ _ => d)
  refine ⟨w,fun A hA f => ?_⟩
  by_cases ha : Nonempty A
  · letI := ha
    obtain ⟨j⟩ : Nonempty (A ↪ Point θ) := hA.trans_eq (mk_ord_toType _).symm
    let a := Function.invFun j
    have hj : Function.LeftInverse a j := Function.leftInverse_invFun j.injective
    have sep (t : U) : ∃ i, (i ∈ code (a t.1).val ↔ i ∈ code (a t.2).val) → a t.1 = a t.2 := by
      by_cases h : a t.1 = a t.2
      · exact ⟨d,fun _ => h⟩
      by_contra! hn
      exact h (Subtype.ext (code.injective (Set.ext (fun i => (hn i).1))))
    choose u hu using sep
    have inj : Function.Injective (fun p : A => sig u p.val) := by
      intro p q h
      simpa only [hj p,hj q] using hu (j p,j q) (by
        dsimp
        rw [hj p,hj q]
        exact Set.ext_iff.mp h _)
    let k : Key := (u,fun i => sig u (a i).val,f ∘ a)
    refine ⟨e k,fun p => ?_⟩
    unfold w
    rw [e.injective.extend_apply]
    change Function.extend (fun i => sig u (a i).val) (f ∘ a) _ (sig u p.val) = f p
    have hex : ∃ i, sig u (a i).val = sig u p.val := ⟨j p,by rw [hj p]⟩
    unfold Function.extend
    rw [dif_pos hex]
    exact congrArg f (inj hex.choose_spec)
  · exact ⟨d,fun a => (ha ⟨a⟩).elim⟩

/-- Whenever two rows share a value, they agree at all indices where
either row takes that value. The rows need not have distinct entries. -/
theorem common_value_colours (hm : ℵ₀ ≤ μ) (he : μ ^ θ = μ) (hx : #X ≤ 2 ^ μ) :
    ∃ c : (Point θ → X) → Point μ, ∀ f g, c f = c g → ∀ i j, f i = g j →
      f i = g i ∧ f j = g j := by
  obtain ⟨w,hw⟩ := engelking_karlowicz hm he hx
  have ht : θ ≤ μ := (cantor θ).le.trans
    ((power_le_power_right ((show (2 : Cardinal.{u}) < ℵ₀ by simp).le.trans hm)).trans_eq he)
  have pick (f : Point θ → X) : ∃ i, InjOn (w i) (range f) := by
    have hr : #(range f) ≤ θ := mk_range_le.trans_eq (mk_ord_toType _)
    obtain ⟨e⟩ : Nonempty ((range f) ↪ Point μ) := (hr.trans ht).trans_eq (mk_ord_toType _).symm
    obtain ⟨i,hi⟩ := hw _ hr e
    refine ⟨i,fun x h y k hxy => ?_⟩
    have h' := e.injective ((hi ⟨x,h⟩).symm.trans (hxy.trans (hi ⟨y,k⟩)))
    exact congrArg Subtype.val h'
  choose p hp using pick
  have hsize : #(Point μ × (Point θ → Point μ)) = #(Point μ) := by
    rw [mk_prod,mk_arrow]
    simp only [Cardinal.lift_id,mk_ord_toType,he,mul_eq_self hm]
  obtain ⟨e⟩ := hsize.le
  refine ⟨fun f => e (p f,w (p f) ∘ f),fun f g h i j heq => ?_⟩
  obtain ⟨h1,h2⟩ := Prod.mk.inj (e.injective h)
  have h3 (t) : w (p f) (f t) = w (p g) (g t) := congrFun h2 t
  refine ⟨hp g (heq.symm ▸ mem_range_self j) (mem_range_self i) ?_,
    hp f (mem_range_self j) (heq ▸ mem_range_self i) ?_⟩
  · exact h1 ▸ h3 i
  · rw [h1]
    exact h1 ▸ h3 j

open Ordinal in
/-- Abraham–Magidor, Lemma 8.26, on all supports of size at most θ.
The isomorphism fixes their intersection pointwise. -/
theorem common_support_colours [LinearOrder X] [WellFoundedLT X] (hm : ℵ₀ ≤ μ)
    (he : μ ^ θ = μ) (hx : #X ≤ 2 ^ μ) :
    ∃ c : {A : Set X // #A ≤ θ} → Point μ, ∀ A B, c A = c B →
      ∃ g : A.val ≃o B.val, ∀ a, a.val ∈ B.val → (g a).val = a.val := by
  obtain ⟨w,hw⟩ := engelking_karlowicz hm he hx
  have hlt : θ < μ := (cantor θ).trans_le
    ((power_le_power_right ((show (2 : Cardinal.{u}) < ℵ₀ by simp).le.trans hm)).trans_eq he)
  have pick (A : {A : Set X // #A ≤ θ}) :
      ∃ t i : Point μ, typein (α := Point μ) (· < ·) t = typeLT A.val ∧
        ∀ a : A.val, typein (α := Point μ) (· < ·) (w i a) = typein (α := A.val) (· < ·) a := by
    have ht : typeLT A.val < typeLT (Point μ) := by
      rw [type_toType,lt_ord,card_type]
      exact A.property.trans_lt hlt
    obtain ⟨t,h⟩ := typein_surj _ ht
    choose f hf using fun a : A.val => typein_surj _ ((typein_lt_type (α := A.val) (· < ·) a).trans ht)
    obtain ⟨i,hi⟩ := hw _ A.property f
    exact ⟨t,i,h,fun a => by rw [hi a]; exact hf _⟩
  choose t i ht hi using pick
  obtain ⟨e⟩ := Cardinal.eq.mp (show #(Point μ × Point μ) = #(Point μ) by
    rw [mk_prod,Cardinal.lift_id,mk_ord_toType,mul_eq_self hm])
  refine ⟨fun A => e (t A,i A),fun A B h => ?_⟩
  obtain ⟨h1,h2⟩ := Prod.mk.inj (e.injective h)
  have ht' := (ht A).symm.trans ((congrArg _ h1).trans (ht B))
  let g : A.val ≃o B.val := OrderIso.ofRelIsoLT (type_eq.mp ht').some
  refine ⟨g,fun a ha => ?_⟩
  have hu : typein (α := B.val) (· < ·) (g a) = typein (α := A.val) (· < ·) a :=
    typein_apply g.toRelIsoLT.toInitialSeg a
  have hv : typein (α := B.val) (· < ·) (g a) = typein (α := B.val) (· < ·) (⟨a.val,ha⟩ : B.val) := by
    rw [hu,← hi A a,← hi B ⟨a.val,ha⟩,h2]
  exact congrArg Subtype.val (typein_injective _ hv)

end InfinitaryCombinatorics.PCF
