import InfinitaryCombinatorics.Forcing.Completion
import InfinitaryCombinatorics.Forcing.Projection

/-! From projections of forcing preorders to complete Boolean embeddings.
Neither separativity nor a largest condition is needed. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {P Q S : Type u} [Preorder P] [Preorder Q] [Preorder S]

theorem completion_ext {a b : Completion P} (h : ∀ p, cone p ≤ a ↔ cone p ≤ b) :
    a = b := by
  apply Heyting.Regular.coe_injective
  ext p
  exact cone_le.symm.trans ((h p).trans cone_le)

theorem cone_le_of_dense {b : Completion P} {p : P}
    (d : ∀ r ≤ p, ∃ t ≤ r, cone t ≤ b) : cone p ≤ b := by
  have h : cone p ≤ ⨆ _ : Unit, b := cone_le_iSup_iff.mpr fun r hr => by
    obtain ⟨t,ht,v⟩ := d r hr
    exact ⟨t,ht,(),v⟩
  simpa using h

/-- Smaller conditions are stronger. A strengthening in the image
need only lift to a further strengthening. -/
structure IsProjection (π : Q → P) : Prop where
  mono : Monotone π
  dense : ∀ p, ∃ q, π q ≤ p
  lift : ∀ q, ∀ p ≤ π q, ∃ t ≤ q, π t ≤ p

namespace IsProjection

variable {π : Q → P} {ρ : S → Q}

theorem comp (h : IsProjection π) (g : IsProjection ρ) : IsProjection (π ∘ ρ) where
  mono := h.mono.comp g.mono
  dense p := by
    obtain ⟨q,hq⟩ := h.dense p
    obtain ⟨s,hs⟩ := g.dense q
    exact ⟨s,(h.mono hs).trans hq⟩
  lift s p hp := by
    obtain ⟨q,le,sub⟩ := h.lift (ρ s) p hp
    obtain ⟨t,ht,u⟩ := g.lift s q le
    exact ⟨t,ht,(h.mono u).trans sub⟩

private noncomputable def pull (π : Q → P) (b : Completion P) :=
  ⨆ r : {r : Q // cone (π r) ≤ b}, cone r.val

variable (h : IsProjection π)
include h

private theorem cone_pull {q : Q} {b : Completion P} :
    cone q ≤ pull π b ↔ cone (π q) ≤ b := by
  refine ⟨fun l => cone_le_of_dense fun p hp => ?_,fun l =>
    le_iSup_of_le (⟨q,l⟩ : {r : Q // cone (π r) ≤ b}) le_rfl⟩
  obtain ⟨t,tq,tp⟩ := h.lift q p hp
  obtain ⟨r,rt,s,rs⟩ := cone_le_iSup_iff.mp l t tq
  have c : Compatible r s.val := cone_compat.mp (fun e =>
    cone_pos r (bot_unique ((le_inf le_rfl rs).trans_eq e)))
  obtain ⟨u,ur,us⟩ := c
  exact ⟨π u,(h.mono (ur.trans rt)).trans tp,(cone_mono (h.mono us)).trans s.property⟩

/-- The complete embedding contravariantly induced by a projection. -/
noncomputable def embed (h : IsProjection π) : CompleteLatticeHom (Completion P) (Completion Q) where
  toFun := pull π
  map_sInf' v := by
    rw [sInf_image',sInf_eq_iInf']
    exact completion_ext fun q => by simp only [h.cone_pull,le_iInf_iff]
  map_sSup' v := by
    rw [sSup_image',sSup_eq_iSup']
    apply le_antisymm
    · refine iSup_le fun s => cone_le_iSup_iff.mpr fun r rs => ?_
      obtain ⟨p,hp,j,l⟩ := cone_le_iSup_iff.mp s.property (π r) (h.mono rs)
      obtain ⟨t,tr,tp⟩ := h.lift r p hp
      exact ⟨t,tr,j,h.cone_pull.mpr ((cone_mono tp).trans l)⟩
    exact iSup_le fun j => iSup_le fun s => h.cone_pull.mpr
      (s.property.trans (le_iSup _ j))

theorem cone_embed {q : Q} {b : Completion P} :
    cone q ≤ h.embed b ↔ cone (π q) ≤ b := h.cone_pull

theorem project_cone (q : Q) : project h.embed (cone q) = cone (π q) := by
  exact le_antisymm ((project_le _).mpr (h.cone_embed.mpr le_rfl))
    (h.cone_embed.mp (le_map_project _ _))

theorem injective : Function.Injective h.embed := by
  intro a b eq
  have refl (x y : Completion P) (e : h.embed x = h.embed y) (p : P) (l : cone p ≤ x) :
      cone p ≤ y := by
    refine cone_le_of_dense fun r rp => ?_
    obtain ⟨q,qr⟩ := h.dense r
    exact ⟨π q,qr,h.cone_embed.mp ((h.cone_embed.mpr ((cone_mono
      (qr.trans rp)).trans l)).trans_eq e)⟩
  exact completion_ext fun p => ⟨refl _ _ eq p,refl _ _ eq.symm p⟩

theorem embed_comp (g : IsProjection ρ) : (h.comp g).embed = g.embed.comp h.embed := by
  ext b : 1
  exact completion_ext fun _ => (h.comp g).cone_embed.trans
    (h.cone_embed.symm.trans g.cone_embed.symm)

end IsProjection


end InfinitaryCombinatorics.Forcing
