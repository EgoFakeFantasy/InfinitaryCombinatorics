import InfinitaryCombinatorics.PCF.TerminalCeiling

/-!
# One club deletes every finite top reading from terminal stations
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem AboveGlobalOmega.clear {hd : δ.IsRegular}
    (h : CutRowData k μ G C) (p₀ : AboveGlobalOmega k μ E hd h.uncountable) :
    ∃ D : Set (Point δ), IsClub D ∧ ∀ j ∈ E ∩ D, ∀ n, (j,0) ∉ G (finStep μ (n+1)) := by
  let J := (pointNS hd h.uncountable).localize E
  let R (n : ℕ) (j : Point δ) := (j,0) ∉ G (finStep μ (n+1))
  have he (n : ℕ) : J.Eventually (R n) := by
    rw [Ideal.eventually_iff_forall_ultrafilterDual_extension]
    intro V hV hv
    obtain ⟨τ,_,ht⟩ := (h.reading 0).realize hV
    have hu : finStep μ (n+1) < τ :=
      (finStep_lt_omegaStep μ (n+1)).trans (p₀ _ ⟨V,hV,hv,ht⟩)
    have hp (t : Point δ × ℕ) : δ < rowArray k t :=
      (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
    exact ((h.system.readout_iff (rowArray_regular h.aleph)
      (fun t => h.pair_small.trans_lt (hp t)) (fun t => (mk_ord_toType δ).trans_lt (hp t))
      hV.1 (fun j => (j,0))).mp ht).2 _ hu
  obtain ⟨D,hD,hh⟩ := global_trace_countable hd h.uncountable E R he
  exact ⟨D,hD,fun j hj => not_not.mp fun hn => hh j hj.2 ⟨hn,hj.1⟩⟩

end InfinitaryCombinatorics.PCF
