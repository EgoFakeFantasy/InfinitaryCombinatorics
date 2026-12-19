import InfinitaryCombinatorics.PCF.Sh805.TerminalFloorDichotomy

/-!
# All terminal addresses obtained on some bounded floor
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
  {y' : Point δ × ℕ → Point δ} {α β ρ : Point δ}
noncomputable section

def floorImage (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) : Set (Point δ) :=
  ⋃ d : ℕ, tailImage (horizontalRow k 0) (terminalFloor k B R d) i

end

theorem FloorAtlas.sub_image (h : FloorAtlas k B R T i τ F) :
    (⋃ d, F d) ⊆ floorImage k B R i := by
  intro t ht
  obtain ⟨d,hd⟩ := mem_iUnion.mp ht
  exact mem_iUnion.mpr ⟨d,((h.cover d).label t hd).2⟩

theorem FloorAtlas.raise_image (h : FloorAtlas k B R T i τ F)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) :
    ∃ g : Point δ → Point δ, ∀ j ∈ floorImage k B R i, g j ∈ ⋃ d, F d ∧
      TerminalTest k B (g j) j ∧ horizontalRow k 0 j ≤ horizontalRow k 0 (g j) := by
  classical
  have aux (j : Point δ) : ∃ t, j ∈ floorImage k B R i → t ∈ ⋃ d, F d ∧
      TerminalTest k B t j ∧ horizontalRow k 0 j ≤ horizontalRow k 0 t := by
    by_cases hj : j ∈ floorImage k B R i
    · obtain ⟨d,hd⟩ := mem_iUnion.mp hj
      obtain ⟨V,hV,hv⟩ := hd
      obtain ⟨s,hs,he⟩ := (h.cover d).covers V hV
      refine ⟨s,fun _ => ⟨mem_iUnion.mpr ⟨d,hs⟩,?_,
        terminal_le_of_mem hk hp hB hV.ultra hv he⟩⟩
      unfold TerminalTest
      rw [← hB.closed _]
      change OnSupport (rowArray k) (B _) (rowArray k (j,0))
      have hf (x) : #(Point δ) < rowArray k x := by
        rcases x with ⟨u,_|n⟩
        · exact (hp u).trans ((lt_omegaStep _).trans (Order.lt_succ _))
        exact (hp u).trans (lt_finStep_succ _ _)
      have hz := hV.ultra.pushforward (fun x => (x,0))
      exact ⟨_,hz,fun hn => (hz.small_iff_not_eventually _).mp hn he,
        (readout_tcf_iff (fun x => (x,0)) (rowArray_regular hk) hf hV.ultra _).mpr hv⟩
    exact ⟨j,fun hx => (hj hx).elim⟩
  exact Classical.axiomOfChoice aux

end InfinitaryCombinatorics.PCF

/-!
# No hidden support above the rightmost cut of the countable atlas
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
  {y' : Point δ × ℕ → Point δ} {α β ρ : Point δ}
theorem FloorAtlas.rightmost_full (h : FloorAtlas k B R T i τ F)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hRE : R ⊆ E) (htop : PrefixTop k E i τ)
    (hg : StrictMono k) (hs : (k β).IsSingular)
    (hr : RightmostCut (horizontalRow k 0) (⋃ d, F d) τ β) :
    RightmostCut (horizontalRow k 0) (floorImage k B R i) τ β := by
  refine ⟨?_,fun j hj => (hr.active j hj).mono fun _ hy =>
    ⟨⟨h.sub_image hy.1.1,hy.1.2⟩,hy.2⟩⟩
  rintro ⟨V,hV,hx,hv⟩
  obtain ⟨g,hg'⟩ := h.raise_image hk hp hB
  have he : V.Eventually (· ∈ (floorImage k B R i ∩ Ici β : Set (Point δ))) :=
    (hV.small_or_compl_small _).resolve_left hx
  have hy : (V.pushforward g).Eventually (· ∈ ((⋃ d, F d) ∩ Ici β : Set (Point δ))) := by
    apply V.eventually_mono he
    intro j hj
    refine ⟨(hg' _ hj.1).1,mem_Ici.mpr (le_of_not_gt fun hl => ?_)⟩
    have hlo := (omegaStep_le (hg hl) hs).trans (hg.monotone (mem_Ici.mp hj.2))
    exact (Order.succ_lt_succ ((hlo.trans_lt (lt_omegaStep _)))).not_ge (hg' _ hj.1).2.2
  have hW := hV.pushforward g
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) hW
  have hon : OnSupport (horizontalRow k 0) ((⋃ d, F d) ∩ Ici β) ν :=
    ⟨_,hW,fun hn => (hW.small_iff_not_eventually _).mp hn hy,hν⟩
  have hlo := (h.read hk hp hRE htop (hon.mono inter_subset_left)).1
  have ht : V.Eventually fun j => (g j,0) ∈ B ν :=
    terminal_generator_large hk hp hB hW hν
  have hhi := terminal_le_of_mem hk hp hB hV hv
    (V.eventually_mono (V.eventually_and he ht) fun j hj =>
      hB.transitive _ (g j,0) hj.2 (hg' _ hj.1.1).2.1)
  exact hr.inactive (le_antisymm hlo hhi ▸ hon)

end InfinitaryCombinatorics.PCF

/-!
# An actual tail cofinality at the rightmost active ordinal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
  {y' : Point δ × ℕ → Point δ} {α β ρ : Point δ}
theorem RightmostCut.at_tail {a : Point δ → Cardinal.{u}}
    (h : RightmostCut a A τ β) (hr : ∀ j, (a j).IsRegular)
    (hp : ∀ j, #(Point δ) < a j) (ht : τ.IsRegular) (hi : i < β) :
    AtTail a A β τ := by
  classical
  have hlim := h.unbounded hr hi
  let J := cutWindow (A ∩ Iio β) β hlim.1
  have hh : J.IsProper := by
    rintro ⟨t,ht',he⟩
    obtain ⟨z,hz,htz,hz'⟩ := hlim.2 _ ht'
    exact he z ⟨hz,hz'⟩ htz trivial
  obtain ⟨V,hV,hl⟩ := exists_ultrafilterDual_ideal_extending J hh
  have hvr := (cutWindow.law hV hl (C := A) Subset.rfl).1
  have aux (j : Point δ) : ∃ D : Ideal (Point δ), D.IsUltrafilterDual ∧
      HasTrueCofinality (frame a D) (length τ) ∧
      (j < β → D.Eventually (· ∈ ((A ∩ Iio β) ∩ Ioi j : Set (Point δ)))) := by
    by_cases hj : j < β
    · obtain ⟨D,hd,he,hv⟩ := h.active _ hj
      exact ⟨D,hd,hv,fun _ => (hd.small_or_compl_small _).resolve_left he⟩
    obtain ⟨D,hd,_,hv⟩ := h.active _ hi
    exact ⟨D,hd,hv,fun hn => (hj hn).elim⟩
  choose D hD hv ha using aux
  have hlo : #(Point δ) < τ := by
    obtain ⟨x,_,hx⟩ := (h.active _ hi).lower hr
    exact (hp x).trans_le hx
  refine ⟨V.fubini D,⟨hV.fubini D hD,?_,?_⟩,
    fubini_tcf hr hp D hD hv hV (constant_tcf ht hlo hV.1)⟩
  · exact (Ideal.fubini_eventually_iff V D _).mpr
      (V.eventually_mono hvr.sites fun t ht' =>
        (D t).eventually_mono (ha t ht'.2) fun _ hx => hx.1)
  intro j hj
  exact (Ideal.fubini_eventually_iff V D _).mpr
    (V.eventually_mono (V.eventually_and hvr.sites (hvr.finalSeg j hj)) fun t ht' =>
      (D t).eventually_mono (ha t ht'.1.2) fun _ hx => ht'.2.trans (mem_Ioi.mp hx.2))

end InfinitaryCombinatorics.PCF

/-!
# The countable atlas and the entire floor image have one last terminal cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
  {y' : Point δ × ℕ → Point δ} {α β ρ : Point δ}
structure LastFloorCut (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) (β : Point δ) : Prop where
  later : i < β
  countable : Order.cof (Iio β) = ℵ₀
  attained : AtTail (horizontalRow k 0) (floorImage k B R i) β τ
  full : RightmostCut (horizontalRow k 0) (floorImage k B R i) τ β
  bounded : τ < μ ∧ τ ∉ range (horizontalRow k 0)
  bounds : omegaSquareStep (k i) ≤ k β ∧ k β < τ

theorem FloorAtlas.maximum (h : FloorAtlas k B R T i τ F)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j) (hB : JechSystem (rowArray k) B)
    (hr : R ⊆ E) (ht : PrefixTop k E i τ) (hR : ∀ t ∈ R, (k t).IsSingular)
    (hU : CutLaw T i U) (hv : TerminalDefect k μ U τ) :
    ∃ β, LastFloorCut k μ B R i τ β ∧
      RightmostCut (horizontalRow k 0) (⋃ d, F d) τ β ∧
      AtTail (horizontalRow k 0) (⋃ d, F d) β τ := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have hreg (t) : (horizontalRow k 0 t).IsRegular := rowArray_regular h0 (t,0)
  obtain ⟨a,ha⟩ := h.select
  obtain ⟨g,hs,_⟩ := ha a (fun _ _ => le_rfl)
  have hτ := h.preserve hs h0 hp hB hr ht hU hv
  have hu' := hU.ultra.pushforward g
  have hx : (U.pushforward g).Eventually (· ∈ ((⋃ d, F d) ∩ Ici i : Set (Point δ))) :=
    (U.pushforward g).eventually_mono (hs.large hU)
      fun _ hj => ⟨hj,h.beyond hu hk hc hg hR hj⟩
  have hm : OnSupport (horizontalRow k 0) ((⋃ d, F d) ∩ Ici i) τ :=
    ⟨_,hu',fun hn => (hu'.small_iff_not_eventually _).mp hn hx,hτ.value⟩
  obtain ⟨t,ht'⟩ := he _ hv.below
  obtain ⟨β,hβ,hy⟩ := hm.rightmost hv.missing hreg
    ⟨t,fun j hj => (ht'.trans_le (hg.monotone hj)).trans (base_lt_horizontalRow k 0 j)⟩
  obtain ⟨ν,hν,hν'⟩ := ultra_tcf_indexed hreg hU.ultra
  have hact := hy.at_tail hreg (fun j => (hp j).trans (base_lt_horizontalRow k 0 j))
    (unique_tcf _ hν' hv.value ▸ hν) hβ
  obtain ⟨V,hV,hv'⟩ := hact
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hV.strict_limit)
  have hs' := hc.singular hg hlim hu (hk β)
  have htV : TerminalDefect k μ V τ := ⟨hv.below,hv.missing,hv'⟩
  exact ⟨β,⟨hβ,hV.countable_trace h.countable
      (V.eventually_mono hV.sites fun _ hj => hj.1),⟨V,hV.enlarge h.sub_image,hv'⟩,
      h.rightmost_full h0 hp hB hr ht hg hs' hy,⟨hv.below,hv.missing⟩,
      ciSup_le (fun m => (hV.terminal_bands hu hk hc hg hs' htV hβ m).le),
      hV.lower hc hg hlim hs' hreg (base_lt_horizontalRow k 0) hv'⟩,
    hy,V,hV,hv'⟩

end InfinitaryCombinatorics.PCF

/-!
# Reading the exact terminal address of each active entry
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
  {y' : Point δ × ℕ → Point δ} {α β ρ : Point δ}
structure GuardedNames (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (τ : Cardinal.{u}) (G : ℕ → Set (Point δ))
    (W : Point δ × ℕ → Ideal (Point δ)) (y : Point δ × ℕ → Point δ) : Prop where
  realized : ∀ x ∈ packetIndex G univ,
    y x ∈ floorImage k B R i ∧ horizontalRow k 0 (y x) < τ ∧
    rowArray k x ≤ horizontalRow k 0 (y x) ∧
    HasTrueCofinality (frame (horizontalRow k 0) (W x)) (length (horizontalRow k 0 (y x)))

theorem GuardedEdge.names (h : GuardedEdge k B R i τ q G l Z)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hq : FloorSchedule q)
    (hn : ¬ OnOneFloor k B R i τ) (hW : GuardedReadout k B R i q G W) :
    ∃ y, GuardedNames k B R i τ G W y := by
  classical
  letI : Nonempty (Point δ) := ⟨i⟩
  obtain ⟨c,hc,_⟩ := h.test W hW
  have aux (x) (hx : x ∈ packetIndex G univ) : ∃ t,
      t ∈ floorImage k B R i ∧ horizontalRow k 0 t < τ ∧
      rowArray k x ≤ horizontalRow k 0 t ∧
      HasTrueCofinality (frame (horizontalRow k 0) (W x)) (length (horizontalRow k 0 t)) := by
    obtain ⟨n,_,s,hs,rfl⟩ := mem_iUnion₂.mp hx
    obtain ⟨hv,ha⟩ := hW.entry n s hs
    obtain ⟨ht,hle,hr⟩ := hc (s,n+1)
    have hlt := lt_of_le_of_ne hle fun heq => hn ⟨q n,_,hv,heq ▸ ht⟩
    obtain ⟨t,he⟩ := hr hlt
    have hv' : HasTrueCofinality (frame (horizontalRow k 0) (W (s,n+1)))
        (length (horizontalRow k 0 t)) := he.symm ▸ ht
    have hm := terminal_generator_large hk hp hB hv.ultra hv'
    refine ⟨t,mem_iUnion.mpr ⟨q n,_,hv,hv'⟩,he.trans_lt hlt,?_,hv'⟩
    exact pairedRow_le_of_generator hk hp hB hv.ultra ha
      ((W _).eventually_mono ((W _).eventually_and hv.sites hm)
        fun j hh => hB.transitive _ (j,0) hh.2 (hh.1.1.2 _ (hq.1 n)))
  choose! y hy using aux
  exact ⟨y,⟨hy⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# The driving filter reads the same ordinal through the inner terminal names
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
  {y' : Point δ × ℕ → Point δ} {α β ρ : Point δ}
theorem GuardedNames.transfer (hy : GuardedNames k B R i τ G W y')
    (h : GuardedEdge k B R i τ q G l Z) (hW : GuardedReadout k B R i q G W)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hH : H.IsUltrafilterDual) (hs : H.Eventually (· ∈ (packetIndex G univ)))
    (ht : HasTrueCofinality (frame (rowArray k) H) (length τ)) :
    HasTrueCofinality (frame (horizontalRow k 0) (H.pushforward y')) (length τ) := by
  obtain ⟨c,hc,hf⟩ := h.test W hW
  have hct := (hf H hH hs ht).2.2
  have hr (x) : (c x).IsRegular := by
    obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
      (fun j => rowArray_regular hk (j,0)) (hW.law x).ultra
    exact unique_tcf _ hρ' (hc x).1 ▸ hρ
  obtain ⟨ν,hν,hν'⟩ := ultra_tcf_indexed (rowArray_regular hk) hH
  have he : H.Eventually fun x => c x = horizontalRow k 0 (y' x) :=
    H.eventually_mono hs fun x hx => unique_tcf _ (hc x).1 (hy.realized _ hx).2.2.2
  apply (readout_tcf_iff y' (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) (fun j => rowArray_progressive hk hp (j,0))
    hH τ).mpr
  exact tcf_of_eventual_eq hr (fun x => rowArray_regular hk (y' x,0))
    hH.1 (unique_tcf _ hν' ht ▸ hν) he hct

theorem GuardedLabels.countable_packet (h : GuardedLabels k B R i τ q G) :
    (packetIndex G univ).Countable := by
  unfold packetIndex
  exact Set.countable_iUnion fun n => Set.countable_iUnion fun _ =>
    ((h.finite n).image _).countable

end InfinitaryCombinatorics.PCF

/-!
# Every true guarded projection has a countable cut between the two endpoints
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
  {y' : Point δ × ℕ → Point δ} {α β ρ : Point δ}
theorem GuardedNames.site_cut (hy : GuardedNames k B R i τ G W y')
    (h : GuardedEdge k B R i τ q G l Z) (hW : GuardedReadout k B R i q G W)
    (hm : LastFloorCut k μ B R i τ β)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hH : H.IsUltrafilterDual) (hs : H.Eventually (· ∈ (packetIndex G univ)))
    (ha : ∀ ξ < k l, H.Eventually fun x => ξ < rowArray k x)
    (ht : HasTrueCofinality (frame (rowArray k) H) (length τ)) :
    ∃ α, CutLaw (floorImage k B R i) α (H.pushforward y') ∧
      TerminalDefect k μ (H.pushforward y') τ ∧ Order.cof (Iio α) = ℵ₀ ∧
      l ≤ α ∧ α ≤ β := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  let D := H.pushforward y'
  have hD := hH.pushforward y'
  have hv : TerminalDefect k μ D τ :=
    ⟨hm.bounded.1,hm.bounded.2,hy.transfer h hW h0 hp hH hs ht⟩
  have hlo : D.Eventually fun t => horizontalRow k 0 t < τ :=
    H.eventually_mono hs fun _ hx => (hy.realized _ hx).2.1
  obtain ⟨α,hα⟩ := terminal_fixed_cut hD h0 hg he hv hlo
  have hs' : D.Eventually (· ∈ (floorImage k B R i)) :=
    H.eventually_mono hs fun _ hx => (hy.realized _ hx).1
  have hsite : D.Eventually (· ∈ (floorImage k B R i ∩ Iio α : Set (Point δ))) :=
    D.eventually_mono (D.eventually_and hs' hα.sites) fun _ hx => ⟨hx.1,hx.2.2⟩
  have hcount : D.Eventually (· ∈ (y' '' packetIndex G univ)) :=
    H.eventually_mono hs fun _ hx => mem_image_of_mem y' hx
  refine ⟨α,⟨hD,hsite,hα.finalSeg⟩,hv,
    hα.countable_trace (h.labels.countable_packet.image y') hcount,?_,?_⟩
  · by_contra! hlt
    have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ _) hα.strict_limit)
    have hsing := hc.singular hg hlim hu (hk α)
    have hlow : H.Eventually fun x => horizontalRow k 0 (y' x) ≤ k α :=
      D.eventually_mono hsite fun t ht' =>
        Order.succ_le_of_lt (hα.terminal_gap hu hk hg hsing hv ht'.2)
    apply hH.1.not_eventually_false
    exact H.eventually_mono (H.eventually_and (H.eventually_and hs hlow) (ha _ (hg hlt)))
      fun _ hx => hx.2.not_ge ((hy.realized _ hx.1.1).2.2.1.trans hx.1.2)
  by_contra! hlt
  have hz : D.Eventually (· ∈ (floorImage k B R i ∩ Ici β : Set (Point δ))) :=
    D.eventually_mono (D.eventually_and hs' (hα.finalSeg _ hlt))
      fun _ hx => ⟨hx.1,hx.2.le⟩
  exact hm.full.inactive ⟨_,hD,fun hn => (hD.small_iff_not_eventually _).mp hn hz,hv.value⟩

end InfinitaryCombinatorics.PCF

/-!
# Two successive receiver gaps are either zero or at least an omega-square block
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
  {y' : Point δ × ℕ → Point δ} {α β ρ : Point δ}
structure JointFloorCuts (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) (l α β : Point δ) (V : Ideal (Point δ)) : Prop where
  image : CutLaw (floorImage k B R i) α V
  value : TerminalDefect k μ V τ
  width : Order.cof (Iio α) = ℵ₀
  bounds : l ≤ α ∧ α ≤ β ∧ k α < τ
  left : l = α ∨ omegaSquareStep (k l) ≤ k α
  right : α = β ∨ omegaSquareStep (k α) ≤ k β

theorem GuardedNames.joint (hy : GuardedNames k B R i τ G W y')
    (h : GuardedEdge k B R i τ q G l Z) (hW : GuardedReadout k B R i q G W)
    (hm : LastFloorCut k μ B R i τ β)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hH : H.IsUltrafilterDual) (hs : H.Eventually (· ∈ (packetIndex G univ)))
    (ha : ∀ ξ < k l, H.Eventually fun x => ξ < rowArray k x)
    (ht : HasTrueCofinality (frame (rowArray k) H) (length τ)) :
    ∃ α, JointFloorCuts k μ B R i τ l α β (H.pushforward y') := by
  obtain ⟨α,hα,hv,hcf,hl,hb⟩ := hy.site_cut h hW hm hu hk hc hg he hH hs ha ht
  refine ⟨α,hα,hv,hcf,⟨hl,hb,(hg.monotone hb).trans_lt hm.bounds.2⟩,?_,?_⟩
  · rcases hl.eq_or_lt with hl'|hl'
    · exact Or.inl hl'
    have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
      (strictLimitPoints_mono (subset_univ _) hα.strict_limit)
    have hsing := hc.singular hg hlim hu (hk α)
    exact Or.inr (ciSup_le (fun m => (hα.terminal_bands hu hk hc hg hsing hv hl' m).le))
  rcases hb.eq_or_lt with hb'|hb'
  · exact Or.inl hb'
  obtain ⟨V,hV,hv'⟩ := hm.attained
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hV.strict_limit)
  have hsing := hc.singular hg hlim hu (hk β)
  have hdef : TerminalDefect k μ V τ := ⟨hm.bounded.1,hm.bounded.2,hv'⟩
  exact Or.inr (ciSup_le (fun m => (hV.terminal_bands hu hk hc hg hsing hdef hb' m).le))

end InfinitaryCombinatorics.PCF

/-!
# A universal bound before the guarded schedule or the arbitrary free height law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
  {y' : Point δ × ℕ → Point δ} {α β ρ : Point δ}
structure BoundedGuardedEdge (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ)) (i : Point δ)
    (τ : Cardinal.{u}) (β : Point δ) (q : ℕ → ℕ) (G : ℕ → Set (Point δ))
    (l : Point δ) (Z : Set ℕ) : Prop extends GuardedEdge k B R i τ q G l Z where
  names : ∀ W, GuardedReadout k B R i q G W → ∃ y,
    GuardedNames k B R i τ G W y ∧ ∀ H : Ideal (Point δ × ℕ), H.IsUltrafilterDual →
      H.Eventually (· ∈ (packetIndex G univ)) →
      (∀ ξ < k l, H.Eventually fun x => ξ < rowArray k x) →
      HasTrueCofinality (frame (rowArray k) H) (length τ) →
      ∃ α, JointFloorCuts k μ B R i τ l α β (H.pushforward y)

theorem GuardedEdge.bound (h : GuardedEdge k B R i τ q G l Z)
    (hm : LastFloorCut k μ B R i τ β)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hB : JechSystem (rowArray k) B) (hq : FloorSchedule q)
    (hn : ¬ OnOneFloor k B R i τ) :
    BoundedGuardedEdge k μ B R i τ β q G l Z := by
  refine ⟨h,fun W hW => ?_⟩
  obtain ⟨y,hy⟩ := h.names (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) hB hq hn hW
  exact ⟨y,hy,fun _ hH hs ha ht => hy.joint h hW hm hu hk hc hg he hH hs ha ht⟩

theorem BoundedGuardedEdge.joint_lift (h : BoundedGuardedEdge k μ B R i τ β q G l Z)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    {J : Ideal ℕ} (hd : J.IsUltrafilterDual) (he : J.Eventually (· ∈ Z))
    (htail : ∀ m, J.Eventually fun n => m ≤ n) :
    ∃ H : Ideal (Point δ × ℕ), H.IsUltrafilterDual ∧
      (∀ S : Set ℕ, H.Eventually (· ∈ (packetIndex G S)) ↔ J.Eventually (· ∈ S)) ∧
      H.Eventually (fun x => rowArray k x < k l) ∧
      (∀ ξ < k l, H.Eventually fun x => ξ < rowArray k x) ∧
      HasTrueCofinality (frame (rowArray k) H) (length τ) ∧
      ∀ W, GuardedReadout k B R i q G W → CutLaw R i (H.fubini W) ∧
        HasTrueCofinality (frame (horizontalRow k 0) (H.fubini W)) (length τ) ∧
        ∃ y α, GuardedNames k B R i τ G W y ∧
          JointFloorCuts k μ B R i τ l α β (H.pushforward y) := by
  obtain ⟨H,hH,hp',hl,hh,hv,hj⟩ := h.toGuardedEdge.lift hk hp hd he htail
  refine ⟨H,hH,hp',hl,hh,hv,fun W hW => ?_⟩
  obtain ⟨y,hy,ht⟩ := h.names W hW
  obtain ⟨α,hα⟩ := ht H hH ((hp' univ).mpr (J.eventually_of_forall fun _ => trivial)) hh hv
  exact ⟨(hj W hW).1,(hj W hW).2,y,α,hy,hα⟩

end InfinitaryCombinatorics.PCF

/-!
# The terminal image of all bounded floors has one attained countable upper cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
  {y' : Point δ × ℕ → Point δ} {α β ρ : Point δ}
theorem ReceiverData.last_floor (h : ReceiverData k μ C D B P r f)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hdm : DominantTrace k μ B E R) (hRE : R ⊆ E) (hED : E ⊆ D) (hR : IsClub R)
    (hn : EscapingFloors k μ B R) :
    ∃ A ⊆ R, IsClub A ∧ ∀ i ∈ A, ∀ U τ, CutLaw A i U → TerminalDefect k μ U τ →
      ∃ β, LastFloorCut k μ B R i τ β ∧
        (∃ F T, FloorAtlas k B R T i τ F ∧
          RightmostCut (horizontalRow k 0) (⋃ d, F d) τ β ∧
          AtTail (horizontalRow k 0) (⋃ d, F d) β τ) ∧
        ∀ q, FloorSchedule q → ∃ G l Z, BoundedGuardedEdge k μ B R i τ β q G l Z := by
  obtain ⟨T,ht,hT,ha⟩ := h.uniform_atlas hd hu hk hc hg he hw hdm hRE hED hR
  obtain ⟨Y,hy,hY,hg'⟩ := h.guarded_edges hd hu hk hc hg he hw hdm hRE hED hR
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  refine ⟨T ∩ Y,inter_subset_left.trans ht,hT.inter hcf hY,fun i hi U τ hU hv => ?_⟩
  have htU := hU.enlarge inter_subset_left
  have hrU := htU.enlarge ht
  have htop := (hdm _ _ _ hrU hv).2.1
  have he' := hn _ _ _ hrU hv
  obtain ⟨F,hF,_⟩ := (ha i hi.1 τ hv.below htop hU.strict_limit.1).resolve_left he'
  have hs (j) (hj : j ∈ R) := hc.singular hg (h.limits j (hED (hRE hj))) hu (hk j)
  obtain ⟨β,hβ,hb,hb'⟩ := hF.maximum hu hk hc hg he h.system hRE htop hs htU hv
  refine ⟨β,hβ,⟨F,T,hF,hb,hb'⟩,fun q hq => ?_⟩
  obtain ⟨G,l,Z,hz⟩ := hg' i hi.2 U τ (hU.enlarge inter_subset_right) hv q hq
  exact ⟨G,l,Z,hz.bound hβ hu hk hc hg he h.system hq he'⟩

end InfinitaryCombinatorics.PCF
