import InfinitaryCombinatorics.PCF.GraphLocalization

/-!
# Turning an ideal limit into a small family of selectors

The height lower bound may depend on the site. The same inner
ultrafilter is used at every chosen graph. The outer ultrafilter
acts on a small index type; height and site quantifiers are not
assumed to commute.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {A I X : Type u} {a : A → Cardinal.{u}} {U : Ideal I}
  {κ τ : Cardinal.{u}} {T : Set A} {r : I → ℕ → A}
  {H : I → Set ℕ} {V : Ideal X} {g : I → ℕ} {f : X → I → ℕ}

/-- Take each selected height first as a function of the site. -/
def heightSum (U : Ideal I) (r : I → ℕ → A) (f : X → I → ℕ)
    (V : Ideal X) : Ideal A :=
  V.fubini fun x => U.pushforward (fun i => r i (f x i))

theorem heightSum_eventually {P : A → Prop} :
    (heightSum U r f V).Eventually P ↔
      V.Eventually fun x => U.Eventually fun i => P (r i (f x i)) := Iff.rfl

theorem heightSum_ultra (hu : U.IsUltrafilterDual) (hv : V.IsUltrafilterDual) :
    (heightSum U r f V).IsUltrafilterDual :=
  hv.fubini _ fun _ => hu.pushforward _

/-- On any prescribed cofinal traces, starting beyond an arbitrary
site-dependent threshold, a small family of choices already has
the correct iterated true cofinality. -/
theorem heightSum_of_generator_limit {B : Cardinal.{u} → Set A}
    (hk : ℵ₀ ≤ κ) (hT : #T ≤ κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    (hprog : ∀ i, #A < a i) (hB : JechSystem a B)
    (hu : U.IsUltrafilterDual)
    (hh : U.Eventually fun i => IsCofinal {n ∈ H i | r i n ∈ T ∩ B τ})
    (hl : ∀ ν < τ, U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ H i → r i n ∉ B ν)
    (g : I → ℕ) :
    ∃ (X : Type u) (_ : #X ≤ κ) (f : X → I → ℕ) (V : Ideal X) (b : X → Cardinal.{u}),
      V.IsUltrafilterDual ∧
      (∀ x, g ≤ f x ∧ U.Eventually fun i => f x i ∈ H i ∧ r i (f x i) ∈ T ∩ B τ) ∧
      (∀ x, (b x).IsRegular ∧ HasTrueCofinality
        (frame a (U.pushforward fun i => r i (f x i))) (length (b x))) ∧
      HasTrueCofinality (frame b V) (length τ) ∧
      HasTrueCofinality (frame a (heightSum U r f V)) (length τ) := by
  classical
  let Z := {w : I → ℕ // U.Eventually fun i => w i ∈ H i ∧ r i (w i) ∈ T ∩ B τ}
  let S (l : I → ℕ) := {w : Z | l ≤ w.val}
  have hn (l) : (S l).Nonempty := by
    have he (i) : ∃ n ≥ l i, IsCofinal {m ∈ H i | r i m ∈ T ∩ B τ} →
        n ∈ H i ∧ r i n ∈ T ∩ B τ := by
      by_cases hi : IsCofinal {m ∈ H i | r i m ∈ T ∩ B τ}
      · obtain ⟨n,h,h'⟩ := hi (l i)
        exact ⟨n,h',fun _ => h⟩
      exact ⟨l i,le_rfl,fun hx => (hi hx).elim⟩
    choose w hw hw' using he
    exact ⟨⟨w,U.eventually_mono hh hw'⟩,hw⟩
  let D (w : Z) := U.pushforward (fun i => r i (w.val i))
  have hd (w) : (D w).IsUltrafilterDual := hu.pushforward _
  choose b hb ht using fun w => ultra_tcf_indexed hr (hd w)
  have he (w : Z) : (D w).Eventually T :=
    U.eventually_mono w.property fun _ hi => hi.2.1
  have he' (w : Z) : (D w).Eventually (B τ) :=
    U.eventually_mono w.property fun _ hi => hi.2.2
  have hx (ν) (hv : ν < τ) : ∃ l, ∀ w ∈ S l, (D w).Small (B ν) := by
    let P (i) (m : ℕ) := ∀ n ≥ m, n ∈ H i → r i n ∉ B ν
    have hw (i) : ∃ m, (∃ z, P i z) → P i m := by
      by_cases hi : ∃ z, P i z
      · obtain ⟨z,hz⟩ := hi
        exact ⟨z,fun _ => hz⟩
      exact ⟨0,fun hz => (hi hz).elim⟩
    choose l hst using hw
    refine ⟨l,fun w hw => ?_⟩
    apply U.subset_small (U.eventually_and (hl ν hv) w.property)
    intro i hi h
    exact hst i h.1 _ (hw i) h.2.1 hi
  have hf := smallOn_of_generator_limit S hn
    (fun l m => ⟨l ⊔ m,fun w hw => sup_le_iff.mp (show l ⊔ m ≤ w.val from hw)⟩)
    hk hT hr hp hprog hB hd ht he he' hx g
  obtain ⟨Y,hy,hc,W,hW,h₁,h₂⟩ := hf.fubini hr hp hd ht
  exact ⟨Y,hc,fun w => w.val.val,W,fun w => b w.val,hW,
    fun w => ⟨hy w.property,w.val.property⟩,fun w => ⟨hb w.val,ht w.val⟩,h₁,h₂⟩

end InfinitaryCombinatorics.PCF
