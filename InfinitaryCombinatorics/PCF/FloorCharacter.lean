import InfinitaryCombinatorics.PCF.FloorActual

/-!
# The complete proper-law criterion on a signed block
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ χ τ ν : Cardinal.{u}} {I A : Type u} {K : Ideal I}
  {u₀ : A → Cardinal.{u}} {B : Cardinal.{u} → Set A} {d : ℕ → A}
  {p p' : I → A} {r : I → ℕ} {n m : ℕ}

theorem FloorVisit.read_iff (v : FloorVisit χ u₀ B K r p)
    (w : FloorMatrix χ u₀ B d) :
    HasTrueCofinality (frame (u₀ ∘ p) K) (length τ) ↔ FloorReading χ K r τ := by
  constructor
  · intro ht
    by_cases hτ : τ < Order.succ (omegaStep χ)
    · have hr := true_length_regular (fun x => w.regular (p x)) v.proper ht
      have hl := (Order.lt_succ_iff.mp hτ).lt_of_ne
        (fun h => (omegaStep_singular w.singular.aleph0_le).not_isRegular (h ▸ hr))
      have hw := (w.system.readout_iff w.regular w.prog v.small v.proper p).mp ht
      have hχ : χ < τ := by
        rcases lt_trichotomy τ χ with h|h|h
        · exact (v.proper.not_eventually_of_forall_not (fun _ z => z.2 z.1)
            (K.eventually_and hw.1 (v.reject_low w h))).elim
        · exact (w.singular.not_isRegular (h ▸ hr)).elim
        exact h
      obtain ⟨l,hl⟩ := below_omegaStep hl
      obtain ⟨n,hn⟩ := mem_finStep_interval hχ hl.le
      left
      refine ⟨n.val,?_,hn⟩
      have hb := v.min_floor w ht n.val fun q hq =>
        (finStep_strictMono χ (Nat.succ_lt_succ hq)).trans_eq hn.symm
      apply K.eventually_mono (K.eventually_and hb (K.eventually_and v.pass hw.1))
      rintro x ⟨hx,hy,hz⟩
      exact (hx.eq_or_lt.resolve_right fun h => hy.2 n.val h (hn ▸ hz)).symm
    have hg : HeightDiverges K r := fun n =>
      v.min_floor w ht (n+1) fun q _ =>
        ((finStep_lt_omegaStep _ _).trans (Order.lt_succ _)).trans_le (not_lt.mp hτ)
    exact Or.inr ⟨hg,unique_tcf _ ht (v.actual_divergent w hg)⟩
  rintro (⟨n,he,rfl⟩ | ⟨hg,rfl⟩)
  · exact v.actual_fixed w he
  exact v.actual_divergent w hg

end InfinitaryCombinatorics.PCF
