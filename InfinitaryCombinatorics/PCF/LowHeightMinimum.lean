import InfinitaryCombinatorics.PCF.StablePanelBlock

/-!
# Realize the minimum on an entire cofinal height set
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
structure HeightRectangle (U : Ideal (Point δ)) (Z : Set ℕ) where
  sites : Set (Point δ)
  large : U.Eventually sites
  heights : Set ℕ
  sub : heights ⊆ Z
  cofinal : IsCofinal heights

theorem PersistentLows.minimum (h : PersistentLows s U τ Z)
    (hr : ∀ j n, (s j n).IsRegular) (hp : ∀ j n, #(ULift.{u} ℕ) < s j n)
    (hy : Y ⊆ Z) (hcof : IsCofinal Y) (hA : U.Eventually A) :
    ∃ j ∈ A, ∃ ν < τ, HeightHit (s j) Y ν ∧
      (∃ W ⊆ Y, IsCofinal W ∧ SpectralTrace (s j) (heightFr W) ν ν) ∧
      ∀ γ, RectangleHit s A Y γ → ν ≤ γ := by
  obtain ⟨γ,hγ,hg⟩ := h Y hy hcof A hA
  obtain ⟨ν,⟨j,hj,L,hL,hl,ht⟩,hmin⟩ :=
    wellFounded_lt.has_min {v | RectangleHit s A Y v} ⟨γ,hg⟩
  have hm (ρ) (hh : RectangleHit s A Y ρ) : ν ≤ ρ := le_of_not_gt (hmin _ hh)
  refine ⟨j,hj,ν,(hm γ hg).trans_lt hγ,⟨L,hL,hl,ht⟩,?_,hm⟩
  obtain ⟨G,hG⟩ := jech_9_5 (hr j) (hp j)
  have he : L.Eventually (G ν) := (hL.small_or_compl_small _).resolve_left
    (ultra_generator (hr j) (hp j) (hG.generates ν) hL ht)
  let W : Set ℕ := {m ∈ Y | (ULift.up m : ULift.{u} ℕ) ∈ G ν}
  have hw : W ⊆ Y := fun _ h' => h'.1
  have hc : IsCofinal W := by
    intro d
    by_contra hn
    have hY : L.Eventually fun n => n.down ∈ Y := hl _ ⟨0,fun _ _ hy h' => h' hy⟩
    exact hL.1.not_eventually_of_forall_not
      (fun n h' => hn ⟨n.down,⟨h'.1,h'.2.1⟩,h'.2.2⟩)
      (L.eventually_and hY (L.eventually_and he ((freeHeights_of_extends hL hl).tail d)))
  refine ⟨W,hw,hc,heightTrace_of_unique (hr j) (hp j) hc ?_⟩
  intro ρ hh
  refine le_antisymm ?_ (hm _ ⟨j,hj,hh.sub hw⟩)
  obtain ⟨M,hM,hm',hv⟩ := hh
  exact hG.tcf_le_of_mem hM hv (hm' _ ⟨0,fun _ _ hx h' => h' hx.2⟩)

end InfinitaryCombinatorics.PCF
