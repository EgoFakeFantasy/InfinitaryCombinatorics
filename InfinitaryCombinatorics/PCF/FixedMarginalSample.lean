import InfinitaryCombinatorics.PCF.SectionProduct

/-!
# One small law retains a full marginal together with all scheduled readings
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X Z Y A I J : Type u} {D : Ideal X} {L : Ideal Z}
  {π : X → Z} {U : Ideal Y} {V : X → Ideal I}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ : Cardinal.{u}} {p : J → I → A} {R : J → Set X} {b : J → Cardinal.{u}}

theorem joint_law_marginal (π : X → Z) (hz : #Z ≤ κ) (hk : ℵ₀ ≤ κ)
    (hj : #J ≤ κ) (ha : #A ≤ κ) (hi : #I ≤ κ)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, κ < a t)
    (hB : JechSystem a B) (hD : D.IsUltrafilterDual)
    (hu : ∀ x, (V x).IsUltrafilterDual) (hR : ∀ j, D.Eventually (R j))
    (ht : ∀ j, HasTrueCofinality (frame (a ∘ p j) (D.fubini V)) (length (b j)))
    (hl : ∀ j i, a (p j i) < b j) :
    ∃ (Y : Type u) (e : Y → X) (U : Ideal Y),
      #Y ≤ κ ∧ U.IsUltrafilterDual ∧ U.pushforward (π ∘ e) = D.pushforward π ∧
      ∀ j, U.Eventually (fun y => e y ∈ R j) ∧
        HasTrueCofinality (frame (a ∘ p j) (U.fubini fun y => V (e y))) (length (b j)) := by
  obtain ⟨K,hK,hc⟩ := LawSection.lift hD π
  let L := D.pushforward π
  let F (f : LawSection L π) := L.pushforward f.val
  let W (f : LawSection L π) := (F f).fubini V
  let M (j : J) := {f : LawSection L π | (F f).Eventually (R j)}
  have hm (j) : K.Eventually (M j) :=
    (Ideal.fubini_eventually_iff K F _).mp (show (K.fubini F).Eventually (R j) from hc.symm ▸ hR j)
  have hw (f : LawSection L π) := ((hD.pushforward π).pushforward f.val).fubini V hu
  have hx : K.fubini W = D.fubini V := congrArg (fun T : Ideal X => T.fubini V) hc
  obtain ⟨Y,f,U,hY,hU,hy⟩ := joint_law_sample hk hj ha hi hr hp hB hK hw hm
    (p := p) (b := b) (by rw [hx]; exact ht) hl
  have hsize : #(Y × Z) ≤ κ := by
    rw [mk_prod,lift_id,lift_id]
    exact (mul_le_mul' hY hz).trans_eq (mul_eq_self hk)
  refine ⟨Y × Z,sectionEval f,sectionProduct U L,hsize,
    sectionProduct.ultra hU (hD.pushforward π),sectionProduct.exact hU f,?_⟩
  intro j
  exact ⟨(Ideal.fubini_eventually_iff U (fun y => L.pushforward (Prod.mk y)) _).mpr
    (hy j).1,(hy j).2⟩

end InfinitaryCombinatorics.PCF
