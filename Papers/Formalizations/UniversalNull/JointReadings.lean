import Formalizations.UniversalNull.DirectedSqueeze
import Formalizations.UniversalNull.ForestEvents

/-! Extend identities from a dense algebra to all joint events, box by box. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Filter Set DiagonalDensity

variable {X Ω A : Type*} [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] [CompleteBooleanAlgebra A]
    (H : Set Ω) (mh : MeasurableSet H)
    (j : BoundedLatticeHom A (events ((residual X).curry (ae ν))))
    (pres : ∀ s, IsLUB (j '' s) (j (sSup s)))
    (D : Set A) (zero : ⊥ ∈ D) (add : ∀ u ∈ D, ∀ v ∈ D, u ⊔ v ∈ D)
    (dense : ∀ x, x ≠ ⊥ → ∃ d ∈ D, d ≠ ⊥ ∧ d ≤ x)
    (p : A → X → ℝ) (mp : ∀ a, Measurable (p a))
    (inc : ∀ a b, a ≤ b → ∀ᶠ x in residual X, p a x ≤ p b x)
    (agree : ∀ d ∈ D, ∀ E, ∀ me : MeasurableSet E, event _ E me = j d →
      ∀ᶠ x in residual X, (ν.restrict H).real (fibre E x) = p d x)
include mh pres zero add dense mp inc agree

theorem squeeze_lower (a : A) (V : Set (X × Ω)) (mv : MeasurableSet V)
    (ev : event _ V mv = j a) :
    ∀ᶠ x in residual X, (ν.restrict H).real (fibre V x) ≤ p a x := by
  let S := {d | d ∈ D ∧ d ≤ a}
  letI : Nonempty S := ⟨⟨⊥,zero,bot_le⟩⟩
  have eq : sSup S = a := by
    refine le_antisymm (sSup_le fun _ h => h.2) ?_
    rw [← disjoint_compl_right_iff,disjoint_iff]
    by_contra no
    obtain ⟨d,hd,ne,le⟩ := dense _ no
    have h : d ≤ sSup S := le_sSup ⟨hd,le.trans inf_le_left⟩
    exact ne (bot_unique ((le_inf h (le.trans inf_le_right)).trans inf_compl_eq_bot.le))
  choose K mk ek using fun i : S => event_rep _ (j i.val)
  have mono {u v : A} (h : u ≤ v) : j u ≤ j v :=
    inf_eq_left.mp (by rw [← InfHomClass.map_inf,inf_eq_left.mpr h])
  have rel (i k : S) (h : i.val ≤ k.val) : Below (residual X) (ν.restrict H) (K i) (K k) := by
    have le : event ((residual X).curry (ae ν)) _ (mk i) ≤ event _ _ (mk k) := by rw [ek,ek]; exact mono h
    filter_upwards [eventually_curry_iff.mp ((event_le _).mp le)] with x hx
    exact (ae_restrict_iff' mh).mpr (hx.mono fun _ h _ => h)
  have bound (i : S) : ∀ᶠ x in residual X, (ν.restrict H).real (fibre (K i) x) ≤ p a x := by
    filter_upwards [agree _ i.property.1 _ _ (ek i),inc _ _ i.property.2] with x e l
    exact e.le.trans l
  apply directed_cap (ν.restrict H) K mk (fun i l =>
    ⟨⟨i.val ⊔ l.val,add _ i.property.1 _ l.property.1,sup_le i.property.2 l.property.2⟩,
      rel i _ le_sup_left,rel l _ le_sup_right⟩) (p a) (mp a) bound
  intro W mw up
  let U := W ∪ Prod.snd ⁻¹' Hᶜ
  have mu : MeasurableSet U := mw.union (mh.compl.preimage measurable_snd)
  have le : event ((residual X).curry (ae ν)) _ mv ≤ event _ _ mu := by
    rw [ev,← eq]
    apply (pres S).2
    rintro _ ⟨d,hd,rfl⟩
    rw [← ek ⟨d,hd⟩,event_le,eventually_curry_iff]
    filter_upwards [up ⟨d,hd⟩] with x hx
    filter_upwards [(ae_restrict_iff' mh).mp hx] with y hy
    exact fun h => or_iff_not_imp_right.mpr fun n => hy (not_not.mp n) h
  filter_upwards [eventually_curry_iff.mp ((event_le _).mp le)] with x hx
  exact (ae_restrict_iff' mh).mpr (hx.mono fun _ h a b => (h b).resolve_right (not_not.mpr a))

theorem squeeze_joint
    (comp : ∀ a, ∀ᶠ x in residual X, p aᶜ x = (ν.restrict H).real univ - p a x)
    (a : A) (V : Set (X × Ω)) (mv : MeasurableSet V) (ev : event _ V mv = j a) :
    ∀ᶠ x in residual X, (ν.restrict H).real (fibre V x) = p a x := by
  have e : event _ Vᶜ mv.compl = j aᶜ := by rw [map_compl',← ev]; rfl
  have low := squeeze_lower ν H mh j pres D zero add dense p mp inc agree
  filter_upwards [low a V mv ev,low aᶜ _ _ e,comp a] with x le ge eq
  change (ν.restrict H).real (fibre V x)ᶜ ≤ _ at ge
  rw [measureReal_compl (show MeasurableSet (fibre V x) from mv.preimage measurable_prodMk_left),eq] at ge
  exact le_antisymm le (by linarith)


/-- The first reading may be merely finitely additive. Both readings
agree at every joint event, with the exceptional base set depending on it. -/
theorem joint_path
    (comp : ∀ a, ∀ᶠ x in residual X, p aᶜ x = (ν.restrict H).real univ - p a x)
    (q : A → X → ℝ) (mq : ∀ a, Measurable (q a))
    (incq : ∀ a b, a ≤ b → ∀ᶠ x in residual X, q a x ≤ q b x)
    (compq : ∀ a, ∀ᶠ x in residual X, q aᶜ x = (ν.restrict H).real univ - q a x)
    (sq : ∀ d ∈ D, p d =ᶠ[residual X] q d) (a : A) : p a =ᶠ[residual X] q a := by
  obtain ⟨V,mv,ev⟩ := event_rep _ (j a)
  have hp := squeeze_joint ν H mh j pres D zero add dense p mp inc agree comp a V mv ev
  have hq := squeeze_joint ν H mh j pres D zero add dense q mq incq (fun d hd E me e =>
    (agree d hd E me e).and (sq d hd) |>.mono fun _ h => h.1.trans h.2) compq a V mv ev
  filter_upwards [hp,hq] with x hx hy
  exact hx.symm.trans hy

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
