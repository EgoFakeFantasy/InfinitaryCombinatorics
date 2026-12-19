import InfinitaryCombinatorics.PCF.Sh805.AboveTraceScreen
import InfinitaryCombinatorics.PCF.Sh805.ColourTests

/-!
# Any stationary subtrace can be kept above a prescribed finite top band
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

theorem AboveGlobalOmega.refine {hd : δ.IsRegular}
    (h : CutRowData k μ G C) (p₀ : AboveGlobalOmega k μ E hd h.uncountable)
    (ht : T ⊆ E) (hs : PcfProject.Stationary T) (b : ℕ) :
    ∃ S ⊆ T, PcfProject.Stationary S ∧
      ∃ d, ∀ j ∈ S, ∀ n ≥ d, aboveFiniteBand G μ b (j,n+1) := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne h.uncountable.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr h.uncountable : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  obtain ⟨D,hD,hx⟩ := p₀.clear h
  choose f hf using fun j => h.hat_list j b
  obtain ⟨d,S,hS,hstat,he⟩ := exists_stationary_eqOn_const_of_small_codomain
    hcf hω f (stationary_inter_isClub hcf hs hD)
  refine ⟨S,hS.trans inter_subset_left,hstat,d,?_⟩
  intro j hj n hn r hr
  exact fun hh => hx j ⟨ht (hS hj).1,(hS hj).2⟩ r
    ((hf j n ((show f j = d from he hj).trans_le hn) r hr).mp hh)

end InfinitaryCombinatorics.PCF

/-!
# A single ladder coordinate has cofinally many stationary fibers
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

theorem cofinal_station_fibers (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hs : PcfProject.Stationary E) (c : Point δ → ℕ → Point δ)
    (hl : ∀ j ∈ E, ∀ n, c j n < j) (hc : ∀ j ∈ E, ∀ y < j, ∃ n, y ≤ c j n) :
    ∃ n : ℕ, IsCofinal {t | PcfProject.Stationary {j ∈ E | c j n = t}} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  have aux (y : Point δ) : ∃ n, ∃ t, y ≤ t ∧ PcfProject.Stationary {j ∈ E | c j n = t} := by
    obtain ⟨y',hy⟩ := exists_gt y
    have hY := stationary_inter_isClub hcf hs (PcfProject.isClub_Ici y')
    obtain ⟨n,S,hS,hs',hn⟩ := station_constant_nat hd hu hY (fun j n => y ≤ c j n)
      (fun j hj => hc j hj.1 y (hy.trans_le hj.2))
    obtain ⟨t,T,hT,ht,he⟩ := exists_stationary_subset_eqOn_const_of_small_initial_segments
      hcf (smallInitialSegments_ord_toType_of_isRegular hd) hs'
      (f := fun j => c j n) (fun j hj => hl j (hS hj).1 n)
    obtain ⟨j,hj⟩ := stationary_nonempty ht
    exact ⟨n,t,(hn j (hT hj)).trans_eq (he hj),stationary_mono
      (fun _ h' => ⟨(hS (hT h')).1,he h'⟩) ht⟩
  obtain ⟨n,T,_,ht,he⟩ := station_constant_nat hd hu (isClub_stationary hcf IsClub.univ)
    (fun y n => ∃ t, y ≤ t ∧ PcfProject.Stationary {j ∈ E | c j n = t}) (fun j _ => aux j)
  refine ⟨n,?_⟩
  intro y
  obtain ⟨z,hz,hy⟩ := stationary_isCofinal ht y
  obtain ⟨t,hzt,h⟩ := he z hz
  exact ⟨t,h,hy.trans hzt⟩

end InfinitaryCombinatorics.PCF

/-!
# Choose disjoint genuine stationary subtraces at countable-cofinal sites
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

theorem disjoint_station_slices (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hs : PcfProject.Stationary E) (he : ∀ j ∈ E, Order.cof (Iio j) = ℵ₀) :
    ∃ S : ℕ → Set (Point δ), (∀ n, S n ⊆ E) ∧ (∀ n, PcfProject.Stationary (S n)) ∧
      ∀ j n m, j ∈ S n → j ∈ S m → n = m := by
  classical
  letI := point_nonempty hd
  choose! c hl hc using fun j hj => site_sequence (he j hj)
  obtain ⟨n,hn⟩ := cofinal_station_fibers hd hu hs c hl hc
  let A := {t | PcfProject.Stationary {j ∈ E | c j n = t}}
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  haveI : Infinite A := aleph0_le_mk_iff.mp (hu.le.trans (hco.symm.trans_le (Order.cof_le hn)))
  let e : ℕ ↪ A := Infinite.natEmbedding A
  refine ⟨fun m => {j ∈ E | c j n = (e m).val},fun _ _ hj => hj.1,
    fun m => (e m).property,?_⟩
  exact fun _ _ _ h h' => e.injective (Subtype.ext (h.2.symm.trans h'.2))

end InfinitaryCombinatorics.PCF

/-!
# Witness arbitrarily high pure codes on arbitrary stationary subtraces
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

theorem AboveGlobalOmega.pure_slice {hd : δ.IsRegular}
    (h : CutRowData k μ G C) (p₀ : AboveGlobalOmega k μ E hd h.uncountable)
    (hc : ∀ ξ < μ, ∃ j, ξ < k j)
    (ht : T ⊆ E) (hs : PcfProject.Stationary T) (a b : ℕ) :
    ∃ S ⊆ T, PcfProject.Stationary S ∧ ∃ n ≥ a, ∃ r, b ≤ r ∧ r ≤ n ∧
      ∀ j ∈ S, LabelScreen G μ (finStep μ (r+1)) (j,n+1) := by
  obtain ⟨A,hA,ha,d,he⟩ := p₀.refine h ht hs b
  let n := max a d
  let J := (pointNS hd h.uncountable).localize (· ∈ A)
  obtain ⟨V,hV,hj⟩ := exists_ultrafilterDual_ideal_extending J
    (global_trace_proper hd h.uncountable ha)
  obtain ⟨τ,_,ht'⟩ := (h.reading (n+1)).realize hV
  have ht'' : τ ∈ ReadingSet (horizontalRow k (n+1)) J := ⟨V,hV,hj,ht'⟩
  obtain ⟨r,hr,rfl⟩ := (h.source_band hd hc ht'').2
  let S := {j ∈ A | LabelScreen G μ (finStep μ (r+1)) (j,n+1)}
  have hx : V.Eventually (· ∈ S) :=
    V.eventually_and (hj _ ⟨_,IsClub.univ,fun _ _ hh => hh.1 hh.2⟩)
      ((h.top_screen (z := fun j => (j,n+1)) (mk_ord_toType δ).le hV.1
        (fun _ h' => hj _ (h.trace_cofinal hd hc A _ h')) r).mp ht')
  have hS : PcfProject.Stationary S := by
    intro D hD
    by_contra hh
    have hD' : V.Eventually (· ∈ D) := hj _ ⟨_,hD,fun _ hz hn => hn.1 hz⟩
    exact hV.1.not_eventually_of_forall_not (fun j hz => hh ⟨j,hz⟩) (V.eventually_and hx hD')
  have hb : b ≤ r := by
    obtain ⟨j,hj⟩ := stationary_nonempty hS
    exact le_of_not_gt fun hl => he j hj.1 n (le_max_right _ _) r hl hj.2.1
  exact ⟨S,fun _ hj => hA hj.1,hS,n,le_max_left _ _,r,hb,hr,fun _ hj => hj.2⟩

end InfinitaryCombinatorics.PCF

/-!
# Reserve disjoint original supports and genuine codes before any outer law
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

structure SlotMenu (G : Cardinal.{u} → Set (Point δ × ℕ)) (μ : Cardinal.{u})
    (E : Set (Point δ)) (a : ℕ) where
  sites : ℕ → Set (Point δ)
  row : ℕ → ℕ
  rank : ℕ → ℕ
  part : ∀ b, sites b ⊆ E
  live : ∀ b, PcfProject.Stationary (sites b)
  apart : ∀ j b c, j ∈ sites b → j ∈ sites c → b = c
  late : ∀ b, a ≤ row b
  grows : ∀ b, b ≤ rank b
  upper : ∀ b, rank b ≤ row b
  screen : ∀ b, ∀ j ∈ sites b, LabelScreen G μ (finStep μ (rank b+1)) (j,row b+1)

theorem AboveGlobalOmega.menu {hd : δ.IsRegular}
    (h : CutRowData k μ G C) (p₀ : AboveGlobalOmega k μ E hd h.uncountable)
    (hc : ∀ ξ < μ, ∃ j, ξ < k j) (hs : PcfProject.Stationary E)
    (he : ∀ j ∈ E, Order.cof (Iio j) = ℵ₀) (a : ℕ) :
    Nonempty (SlotMenu G μ E a) := by
  obtain ⟨S,hS,hst,hdis⟩ := disjoint_station_slices hd h.uncountable hs he
  choose T ht hl n hn r hr hu hc' using fun b => p₀.pure_slice h hc (hS b) (hst b) a b
  exact ⟨⟨T,n,r,fun b => (ht b).trans (hS b),hl,
    fun j b c hb hd' => hdis j b c (ht b hb) (ht c hd'),hn,hr,hu,hc'⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# A single source graph and a single cut schedule realize all disjoint slots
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

theorem SlotMenu.schedule (u : SlotMenu G μ E a)
    (R : X → ℕ → Prop) (h : ∀ x b c, R x b → R x c → b = c) :
    ∃ s : X → ℕ, (∀ x, a ≤ s x) ∧ ∀ x b, R x b → s x = u.row b := by
  classical
  let s (x : X) := if h : ∃ b, R x b then u.row h.choose else a
  refine ⟨s,?_,?_⟩
  · intro x
    unfold s
    split
    · exact u.late _
    exact le_rfl
  intro x b hb
  have hx : ∃ c, R x c := ⟨b,hb⟩
  have hs₀ : s x = u.row hx.choose := dif_pos hx
  rw [hs₀,h x _ b hx.choose_spec hb]

theorem SlotMenu.aligned (u : SlotMenu G μ E a) (w : ClubReservoir E P) :
    ∃ (f : Point δ → ℕ) (m : CutFiber P → ℕ), (∀ j, a ≤ f j) ∧ (∀ x, a ≤ m x) ∧
      (∀ j b, j ∈ u.sites b → f j = u.row b) ∧
      ∀ x b, x.law.Eventually (· ∈ (u.sites b)) → m x = u.row b := by
  obtain ⟨f,hf,he⟩ := u.schedule (fun j b => j ∈ u.sites b) u.apart
  have hd (x : CutFiber P) (b c : ℕ) (hb : x.law.Eventually (· ∈ (u.sites b)))
      (hc : x.law.Eventually (· ∈ (u.sites c))) : b = c := by
    by_contra hn
    exact (x.cut w.toClubPressure).ultra.1.not_eventually_of_forall_not
      (fun j hj => hn (u.apart j b c hj.1 hj.2)) (x.law.eventually_and hb hc)
  obtain ⟨m,hm,hg⟩ := u.schedule _ hd
  exact ⟨f,m,hf,hm,he,hg⟩

end InfinitaryCombinatorics.PCF

/-!
# Select genuine ultra lifts once, before selecting a height ultrafilter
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

theorem SlotMenu.laws (u : SlotMenu G μ E a) (w : ClubReservoir E P)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    ∃ W : ULift.{u} ℕ → Ideal (CutFiber P), ∀ s, (W s).IsUltrafilterDual ∧
      (cutFiberIdeal P hd hu).Le (W s) ∧
      ((W s).fubini CutFiber.law).Eventually (· ∈ (u.sites s.down)) := by
  have test (s : ULift.{u} ℕ) :
      ∃ K : Ideal (CutFiber P), K.IsUltrafilterDual ∧ (cutFiberIdeal P hd hu).Le K ∧
        (K.fubini CutFiber.law).Eventually (· ∈ (u.sites s.down)) := by
    obtain ⟨J,hJ,hl,_,he⟩ := w.trace_lift hd hu (u.part s.down) (u.live s.down)
    obtain ⟨Q,hQ,hq⟩ := exists_ultrafilterDual_ideal_extending J hJ
    have ht : (J.fubini CutFiber.law).Eventually (· ∈ (u.sites s.down)) := by
      rw [he]
      exact ⟨_,IsClub.univ,fun _ _ hh => hh.1 hh.2⟩
    exact ⟨Q,hQ,Ideal.le_trans hl hq,fubini_above hq CutFiber.law _ ht⟩
  choose W hW using test
  exact ⟨W,hW⟩

end InfinitaryCombinatorics.PCF

/-!
# Choose both schedules and the actual slices simultaneously before taking sums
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
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

structure SlotRealization (u₀ : SlotMenu G μ E a) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (f : Point δ → ℕ) (m : CutFiber P → ℕ) (W : ULift.{u} ℕ → Ideal (CutFiber P)) : Prop where
  source : ∀ j, a ≤ f j
  left : ∀ x, a ≤ m x
  graph : ∀ j b, j ∈ u₀.sites b → f j = u₀.row b
  schedule : ∀ x b, x.law.Eventually (· ∈ (u₀.sites b)) → m x = u₀.row b
  ultra : ∀ s, (W s).IsUltrafilterDual
  base : ∀ s, (cutFiberIdeal P hd hu).Le (W s)
  trace : ∀ s, ((W s).fubini CutFiber.law).Eventually (· ∈ (u₀.sites s.down))

theorem SlotMenu.realize (z₀ : SlotMenu G μ E a) (w : ClubReservoir E P)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    ∃ f m, ∃ W : ULift.{u} ℕ → Ideal (CutFiber P), SlotRealization z₀ hd hu f m W := by
  obtain ⟨f,m,hf,hm,hg,hx⟩ := z₀.aligned w
  obtain ⟨W,hW⟩ := z₀.laws w hd hu
  exact ⟨f,m,W,hf,hm,hg,hx,fun s => (hW s).1,fun s => (hW s).2.1,fun s => (hW s).2.2⟩

noncomputable section

def slotValue (z₀ : SlotMenu G μ E a) (s : ULift.{u} ℕ) : Cardinal.{u} :=
  finStep μ (z₀.rank s.down + 1)

end

theorem slotValue.regular (z₀ : SlotMenu G μ E a) (hm : μ.IsSingular)
    (s : ULift.{u} ℕ) : (slotValue z₀ s).IsRegular :=
  finStep_regular hm.aleph0_le _

end InfinitaryCombinatorics.PCF

/-!
# The two chosen schedules agree under each genuine inner law and on all sums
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
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

theorem SlotRealization.pair_eq (q : SlotRealization u₀ hd hu f m W)
    (s : ULift.{u} ℕ) :
    (W s).Eventually fun x => x.law.Eventually (fun j => f j = m x) := by
  exact (W s).eventually_mono
    (show (W s).Eventually (fun x => x.law.Eventually (· ∈ (u₀.sites s.down))) from q.trace s)
    fun x hx => x.law.eventually_mono hx fun j hj =>
      (q.graph j _ hj).trans (q.schedule x _ hx).symm

theorem SlotRealization.extension (q : SlotRealization u₀ hd hu f m W)
    (J : Ideal (ULift.{u} ℕ)) : (cutFiberIdeal P hd hu).Le (J.fubini W) :=
  fun _ hS => J.eventually_of_forall fun s => q.base s _ hS

theorem SlotRealization.push (q : SlotRealization u₀ hd hu f m W)
    (J : Ideal (ULift.{u} ℕ)) :
    ((J.fubini W).fubini CutFiber.law).pushforward (fun j => (j,f j+1)) =
      (J.fubini W).fubini (selectedRowLaw m) := by
  let K := J.fubini W
  have he : K.Eventually (fun x => x.law.Eventually (fun j => f j = m x)) :=
    J.eventually_of_forall q.pair_eq
  refine Ideal.ext fun A => ?_
  change K.Eventually (fun x => x.law.Small (fun j => A (j,f j+1))) ↔
    K.Eventually (fun x => x.law.Small (fun j => A (j,m x+1)))
  constructor
  · intro ht
    apply K.eventually_mono (K.eventually_and he ht)
    intro x hx
    apply x.law.subset_small (x.law.union_small hx.1 hx.2)
    intro j hj
    by_cases hh : f j = m x
    · exact Or.inr (by rw [hh]; exact hj)
    exact Or.inl hh
  intro ht
  apply K.eventually_mono (K.eventually_and he ht)
  intro x hx
  apply x.law.subset_small (x.law.union_small hx.1 hx.2)
  intro j hj
  by_cases hh : f j = m x
  · exact Or.inr (by rw [← hh]; exact hj)
  exact Or.inl hh

end InfinitaryCombinatorics.PCF

/-!
# Each genuine graph on a prescribed slice has the scheduled true code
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
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

theorem SlotRealization.plain (q : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (s : ULift.{u} ℕ) :
    HasTrueCofinality (frame (pairedRow k f) ((W s).fubini CutFiber.law))
      (length (slotValue u₀ s)) := by
  let V := (W s).fubini CutFiber.law
  have hv : V.IsUltrafilterDual := (q.ultra s).fubini _ fun x => (x.cut w.toClubPressure).ultra
  apply (h.top_screen (z := fun j => (j,f j+1)) (mk_ord_toType δ).le hv.1
    (w.trace_sites hd hu (q.base s) h hc) (u₀.rank s.down)).mpr
  refine V.eventually_mono (q.trace s) ?_
  intro j hj
  change LabelScreen G μ (finStep μ (u₀.rank s.down+1)) (j,f j+1)
  rw [q.graph _ _ hj]
  exact u₀.screen s.down j hj

theorem SlotRealization.plain_quotient (q : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (J : Ideal (ULift.{u} ℕ)) :
    LabelQuotient (pairedRow k f) J (fun s => (W s).fubini CutFiber.law) id (slotValue u₀) := by
  have hw : #(ULift.{u} ℕ) = ℵ₀ := by simp only [mk_uLift,mk_nat,lift_aleph0]
  have hb (j) : k j < pairedRow k f j := lt_finStep_succ _ _
  refine ⟨fun j => finStep_regular (h.aleph j) _,fun j => (h.size j).trans (hb j),
    fun j => hw.trans_lt ((h.aleph j).trans_lt (hb j)),slotValue.regular u₀ h.singular,
    fun s => hw.trans_lt (h.singular.aleph0_le.trans_lt (lt_finStep_succ _ _)),?_,?_⟩
  · exact fun s => (q.ultra s).fubini _ (fun x => (x.cut w.toClubPressure).ultra)
  exact J.eventually_of_forall (q.plain h hc w)

end InfinitaryCombinatorics.PCF

/-!
# Each actual address product on a slice has that same true code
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
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

theorem SlotRealization.raw (q : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (s : ULift.{u} ℕ) :
    HasTrueCofinality (frame (rowArray k) ((W s).fubini (selectedRowLaw m)))
      (length (slotValue u₀ s)) := by
  have e : (Ideal.excludePoint s).fubini W = W s :=
    Ideal.ext fun S => Ideal.excludePoint_eventually_iff s (fun t => (W t).Small S)
  have he : ((W s).fubini CutFiber.law).pushforward (fun j => (j,f j+1)) =
      (W s).fubini (selectedRowLaw m) := by
    have hx := q.push (Ideal.excludePoint s)
    rw [e] at hx
    exact hx
  rw [← he]
  exact (readout_tcf_iff (fun j => (j,f j+1)) (rowArray_regular h.aleph)
    (fun t => (h.size t.1).trans (base_lt_horizontalRow k t.2 t.1))
    ((q.ultra s).fubini _ (fun x => (x.cut w.toClubPressure).ultra)) _).mpr
      (q.plain h hc w s)

theorem SlotRealization.address_quotient (q : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (t : AddressTable k μ D p) (hD : IsClub D)
    (J : Ideal (ULift.{u} ℕ)) :
    LabelQuotient (addressValue k μ) J
      (fun s => (W s).pushforward fun x => p x (m x)) id (slotValue u₀) := by
  have hw : #(ULift.{u} ℕ) = ℵ₀ := by simp only [mk_uLift,mk_nat,lift_aleph0]
  refine ⟨h.book_regular,fun y => h.book_size.trans_lt (h.book_large hd y),
    fun y => hw.trans_lt (hu.trans (h.book_large hd y)),slotValue.regular u₀ h.singular,
    fun s => hw.trans_lt (h.singular.aleph0_le.trans_lt (lt_finStep_succ _ _)),
    fun s => (q.ultra s).pushforward _,J.eventually_of_forall ?_⟩
  intro s
  exact (((t.moving hD w.toClubPressure h hd m).extend
    (q.base s)).proper_iff (q.ultra s).1).mp (q.raw h hc w s)

end InfinitaryCombinatorics.PCF

/-!
# The same summed law compares the graph and the genuine cut addresses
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
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

theorem SlotRealization.transport (q : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (t : AddressTable k μ D p) (hD : IsClub D)
    (hJ : J.IsProper) (τ : Cardinal.{u}) :
    let K := J.fubini W
    let V := K.fubini CutFiber.law
    let L := K.pushforward (fun x => p x (m x))
    (HasTrueCofinality (frame (pairedRow k f) V) (length τ) ↔
      HasTrueCofinality (frame (slotValue u₀) J) (length τ)) ∧
    (HasTrueCofinality (frame (addressValue k μ) L) (length τ) ↔
      HasTrueCofinality (frame (slotValue u₀) J) (length τ)) := by
  exact ⟨(q.plain_quotient h hc w J).proper_iff hJ,
    (q.address_quotient h hc w t hD J).proper_iff hJ⟩

theorem SlotRealization.spectrum (q : SlotRealization u₀ hd hu f m W)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (w : ClubReservoir E P) (t : AddressTable k μ D p) (hD : IsClub D)
    (J : Ideal (ULift.{u} ℕ)) :
    let K := J.fubini W
    let V := K.fubini CutFiber.law
    let L := K.pushforward (fun x => p x (m x))
    ReadingSet (pairedRow k f) V = ReadingSet (slotValue u₀) J ∧
    ReadingSet (addressValue k μ) L = ReadingSet (slotValue u₀) J := by
  exact ⟨(q.plain_quotient h hc w J).spectrum,
    (q.address_quotient h hc w t hD J).spectrum⟩

end InfinitaryCombinatorics.PCF

/-!
# A normal upper bound pins the entire remaining trace to the terminal hat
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
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

theorem AboveGlobalOmega.terminal_hat (p₀ : AboveGlobalOmega k μ E hd hu)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (q : TracePlateau k μ G E d) :
    ((pointNS hd hu).localize (· ∈ E)).Eventually fun j => (j,0) ∈ G (Order.succ (omegaStep μ)) := by
  let T := {j : Point δ | (j,0) ∉ G (Order.succ (omegaStep μ)) ∧ j ∈ E}
  by_contra hn
  have hs : PcfProject.Stationary T := by
    intro D hD
    by_contra hd'
    exact hn ⟨D,hD,fun j hj hj' => hd' ⟨j,hj',hj⟩⟩
  obtain ⟨i,hi,_⟩ := hs _ IsClub.univ
  obtain ⟨U,hU,ht,hs',ν,_,hν,he⟩ :=
    NormalHeight.base.block.succ.stationary (k := k) hd hu ((h.large i).trans (h.below i))
      h.singular h.below h.continuous (fun ρ hρ => by
        obtain ⟨t,ht⟩ := hc _ hρ
        exact ⟨t,fun j hj => ht.trans_le (h.strict.monotone hj)⟩)
      (h.reading 0).regular (fun j => (h.large j).trans (base_lt_horizontalRow k 0 j))
      (fun j _ => ⟨base_lt_horizontalRow k 0 j,q.small_entry h hd (j,0),le_rfl⟩) hs
  have hl : ((pointNS hd hu).localize (· ∈ E)).Le U := by
    intro A hA
    exact U.subset_small (U.union_small (hs' _ hA) ht) fun j hj => by
      by_cases hx : j ∈ E
      · exact Or.inl ⟨hj,hx⟩
      exact Or.inr (fun ht' => hx ht'.2)
  have eq : ν = Order.succ (omegaStep μ) :=
    le_antisymm hν (Order.succ_le_iff.mpr (p₀ ν ⟨U,hU,hl,he⟩))
  have hp (t : Point δ × ℕ) : δ < rowArray k t :=
    (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
  have hg := ((h.system.readout_iff (rowArray_regular h.aleph)
    (fun t => h.pair_small.trans_lt (hp t)) (fun t => (mk_ord_toType δ).trans_lt (hp t))
    hU.1 (fun j => (j,0))).mp he).1
  rw [eq] at hg
  exact hU.1.not_eventually_of_forall_not (fun _ hj => hj.1.1 hj.2)
    (U.eventually_and ht hg)

end InfinitaryCombinatorics.PCF

/-!
# The terminal is globally exact once finite returns are excluded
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
  {hd : δ.IsRegular} {hu : ℵ₀ < δ} {u₀ : SlotMenu G μ E a}
  {W : ULift.{u} ℕ → Ideal (CutFiber P)} {J : Ideal (ULift.{u} ℕ)}
  {s : ULift.{u} ℕ}

theorem AboveGlobalOmega.total (p₀ : AboveGlobalOmega k μ E hd hu)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (q : TracePlateau k μ G E d) (hv : V.IsProper) (he : ((pointNS hd hu).localize (· ∈ E)).Le V) :
    HasTrueCofinality (frame (horizontalRow k 0) V) (length (Order.succ (omegaStep μ))) := by
  apply (tcf_iff_on_extensions (h.reading 0).regular
    (V.eventually_of_forall (h.reading 0).prog) hv).mpr
  intro U hU hu'
  have hl : ((pointNS hd hu).localize (· ∈ E)).Le U := fun _ ha => hu' _ (he _ ha)
  obtain ⟨ν,_,ht⟩ := (h.reading 0).realize hU
  have hq : ν = Order.succ (omegaStep μ) := by
    refine le_antisymm (le_of_not_gt ?_) (Order.succ_le_iff.mpr (p₀ _ ⟨U,hU,hl,ht⟩))
    intro hn
    have hp (t : Point δ × ℕ) : δ < rowArray k t :=
      (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
    have ha := ((h.system.readout_iff (rowArray_regular h.aleph)
      (fun t => h.pair_small.trans_lt (hp t)) (fun t => (mk_ord_toType δ).trans_lt (hp t))
      hU.1 (fun j => (j,0))).mp ht).2 _ hn
    have hm : U.Eventually (fun j => (j,0) ∈ G (Order.succ (omegaStep μ))) :=
      hl _ (p₀.terminal_hat h hc q)
    exact hU.1.not_eventually_of_forall_not (fun _ hj => hj.1 hj.2) (U.eventually_and ha hm)
  exact hq ▸ ht

theorem AboveGlobalOmega.ceiling (p₀ : AboveGlobalOmega k μ E hd hu)
    (h : CutRowData k μ G C) (hc : ∀ ξ < μ, ∃ i, ξ < k i)
    (q : TracePlateau k μ G E d) (hv : V.IsProper) (he : ((pointNS hd hu).localize (· ∈ E)).Le V)
    (hf : ∀ j, d ≤ f j) (ht : HasTrueCofinality (frame (pairedRow k f) V) (length τ)) :
    τ ≤ Order.succ (omegaStep μ) := by
  refine le_of_not_gt fun hn => ?_
  have hp (t : Point δ × ℕ) : δ < rowArray k t :=
    (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
  have ha := ((h.system.readout_iff (rowArray_regular h.aleph)
    (fun t => h.pair_small.trans_lt (hp t)) (fun t => (mk_ord_toType δ).trans_lt (hp t))
    hv (fun j => (j,f j+1))).mp ht).2 _ hn
  have hm : V.Eventually (fun j => (j,0) ∈ G (Order.succ (omegaStep μ))) :=
    he _ (p₀.terminal_hat h hc q)
  have hl : V.Eventually (· ∈ E) := he _ ⟨_,IsClub.univ,fun _ _ hh => hh.1 hh.2⟩
  exact hv.not_eventually_of_forall_not
    (fun j hj => hj.1 (h.system.transitive _ _ hj.2.1 (q.tail _ hj.2.2 _ (hf j))))
    (V.eventually_and ha (V.eventually_and hm hl))

end InfinitaryCombinatorics.PCF
