import InfinitaryCombinatorics.PCF.SpectralRelayTests

/-!
# Transport of an old table and its incidence relation

On a subproduct the old ranks which disappear cannot be needed
in any of the restricted tests.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y Z : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ D : Set Cardinal.{u}}

/-- No injectivity assumption on the map of coordinates is needed. -/
theorem SpectralTransfer.pull_rows {K : Type u}
    (tr : SpectralTransfer a b G)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, #I < a i) (p : K → I) (hp : ∀ i, #K < a (p i))
    (q : Z → X) (ok : ∀ z, Possible (a ∘ p) (b (q z))) :
    SpectralTransfer (a ∘ p) (b ∘ q) (fun z => p ⁻¹' G (q z)) := by
  have rc (i) := hr (p i)
  apply SpectralExpansionBound.transfer _ rc hp ok
  intro ν h
  obtain ⟨S,g⟩ := progressive_generator rc hp h
  have sm := (below_image_iff p hr hp _).mpr g.small
  refine ⟨S,g,(below_image_iff p hr hp _).mp ((belowIdeal a _).subset_small
    (tr.expansion_small hr ha sm) ?_)⟩
  rintro _ ⟨i,⟨z,hit,ig⟩,rfl⟩
  exact ⟨q z,(onSupport_image_local p hr _ (fun i _ => (mk_set_le _).trans_lt
    (hp i))).mpr hit,ig⟩

/-- Pull the incidence along restrictions on both sides. -/
theorem SpectralRelay.pull_rows (h : SpectralRelay a b d C)
    (hr : ∀ i, (a i).IsRegular) (S : Set I)
    (hp : ∀ i : S, #S < a i.val) :
    let c (i : S) := a i.val
    let O := {x | Possible c (b x)}
    let N := {y | Possible c (d y)}
    SpectralRelay c (fun x : O => b x.val) (fun y : N => d y.val)
      (fun y => Subtype.val ⁻¹' C y.val) := by
  intro c O N y T ht
  have ex := (onSupport_image_local Subtype.val hr T
    (fun i _ => (mk_set_le _).trans_lt (hp i))).mpr ht
  obtain ⟨x,hx,obs⟩ := h _ _ ex
  have lo := (onSupport_image_local Subtype.val hr T
    (fun i _ => (mk_set_le _).trans_lt (hp i))).mp obs
  have ok : Possible c (b x) := by
    obtain ⟨U,hu,_,hc⟩ := lo
    obtain ⟨θ,r,t⟩ := ultra_tcf_indexed (a := c) (fun i => hr _) hu
    obtain rfl := unique_tcf _ hc t
    exact ⟨r,U,hu,hc⟩
  exact ⟨⟨x,ok⟩,hx,lo⟩

end InfinitaryCombinatorics.PCF
