import InfinitaryCombinatorics.PCF.SharedCutLanding

/-!
# Uniform omission cutoffs on a stationary family with all intermediate stations high
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

def SharedHighLeaves (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E H : Set (Point δ))
    (i : Point δ) (a R : ℕ) : Prop :=
  ∃ T X Y e x q L b c z,
    SharedCutWitness k G E T X Y i a R e x q L b c z ∧
      SharedCutSpine k E H T X i a (firstHatTest k G i) e x q L b c z

theorem SharedCutFamily.stationary_leaves (w : SharedCutFamily k E H a)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hs : ∀ i ∈ E, (k i).IsSingular)
    (hh : PcfProject.Stationary H) (hc : ∀ j ∈ H, Order.cof (Iio j) = ℵ₀) :
    ∃ R, PcfProject.Stationary {i ∈ H ∩ StrictLimitPoints H |
      Order.cof (Iio i) = ℵ₀ ∧ SharedHighLeaves k G E H i a R} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne h.uncountable.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr h.uncountable : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have aux (i) (hi : i ∈ H ∩ StrictLimitPoints H) :
      ∃ R, SharedHighLeaves k G E H i a R := by
    obtain ⟨T,X,e,x,q,L,b,c,z,p⟩ := w.spine h hc hi (firstHatTest k G i)
    obtain ⟨Y,v⟩ := p.trim
    have ht := p.high i (mem_insert i T)
    obtain ⟨R,hR⟩ := v.omit h ht
    exact ⟨R,T,X,Y,e,x,q,L,b,c,z,
      ⟨p.toDoubleRowSource,p.pool,p.countable,ht,v,hR,fun l hl => hs l (p.pool (v.pool hl))⟩,p⟩
  have hS := stationary_inter_isClub hcf hh
    (strictLimitPoints_isClub hcf (stationary_isCofinal hh))
  choose! f hf using aux
  obtain ⟨R,Z,hZ,hz,hR⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω f hS
  refine ⟨R,PcfProject.stationary_mono ?_ hz⟩
  intro i hi
  exact ⟨hZ hi,hc _ (hZ hi).1,(show f i = R from hR hi) ▸ hf i (hZ hi)⟩

end InfinitaryCombinatorics.PCF
