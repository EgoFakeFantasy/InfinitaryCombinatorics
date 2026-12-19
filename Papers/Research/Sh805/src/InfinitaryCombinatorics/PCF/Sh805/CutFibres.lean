import InfinitaryCombinatorics.PCF.Sh805.Reservoirs

/-!
# Finite colour tests on fibres of actual cut laws

At an edge both the site and its inner law see the given club.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section CutFiber

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

abbrev CutFiber (P : Point δ → Set (Ideal (Point δ))) :=
  {x : Point δ × Ideal (Point δ) // x.2 ∈ P x.1}

def CutFiber.site (x : CutFiber P) : Point δ := x.val.1

def CutFiber.law (x : CutFiber P) : Ideal (Point δ) := x.val.2

theorem CutFiber.valid (x : CutFiber P) : x.law ∈ P x.site := x.property

def fiberRegion (P : Point δ → Set (Ideal (Point δ))) (D : Set (Point δ)) :
    Set (CutFiber P) := {x | x.site ∈ D ∧ x.law.Eventually (· ∈ D)}

theorem fiberRegion.mono (h : S ⊆ D) : fiberRegion P S ⊆ fiberRegion P D :=
  fun x hx => ⟨h hx.1,x.law.eventually_mono hx.2 fun _ ht => h ht⟩

end CutFiber

section CutFiberIdeal

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

def cutFiberIdeal (P : Point δ → Set (Ideal (Point δ))) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) : Ideal (CutFiber P) where
  Small A := ∃ D, IsClub D ∧ ∀ x ∈ fiberRegion P D, ¬ A x
  empty_small := ⟨univ,IsClub.univ,fun _ _ => id⟩
  subset_small := by
    rintro _ _ ⟨D,hD,h⟩ hsub
    exact ⟨_,hD,fun x hx hz => h x hx (hsub x hz)⟩
  union_small := by
    rintro _ _ ⟨D,hD,h⟩ ⟨T,hT,h'⟩
    let _ := Cardinal.noMaxOrder hd.aleph0_le
    have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
    refine ⟨_,hD.inter hco hT,?_⟩
    rintro x hx (hs|hs)
    · exact h x (fiberRegion.mono inter_subset_left hx) hs
    exact h' x (fiberRegion.mono inter_subset_right hx) hs

end CutFiberIdeal

section CutColorEdge

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}

def CutSelfReturn (P : Point δ → Set (Ideal (Point δ))) (hd : δ.IsRegular) (hu : ℵ₀ < δ) : Prop :=
  ∃ K : Ideal (CutFiber P), K.IsUltrafilterDual ∧ (cutFiberIdeal P hd hu).Le K ∧
    K.pushforward CutFiber.site = K.fubini CutFiber.law

def CutColorEdge (P : Point δ → Set (Ideal (Point δ))) : Prop :=
  ∀ (L : Type u) [Fintype L] (c : Point δ → L) (D : Set (Point δ)), IsClub D →
    ∃ x : CutFiber P, x.site ∈ D ∧ x.law.Eventually (fun j => j ∈ D ∧ c j = c x.site)

theorem CutSelfReturn.edge (h : CutSelfReturn P hd hu) : CutColorEdge P := by
  classical
  obtain ⟨K,hK,hle,he⟩ := h
  intro L _ c D hD
  obtain ⟨t,_,ht⟩ := hK.exists_eventually_of_finset_cover
    (P := fun t x => c x.site = t) Finset.univ
    (K.eventually_of_forall fun _ => ⟨_,Finset.mem_univ _,rfl⟩)
  have hn : (K.pushforward CutFiber.site).Eventually (fun j => c j = t) := ht
  rw [he,Ideal.fubini_eventually_iff] at hn
  have hm : K.Eventually (· ∈ (fiberRegion P D)) := hle _ ⟨D,hD,fun _ hx hh => hh hx⟩
  by_contra hno
  apply hK.1.not_eventually_of_forall_not _ (K.eventually_and hm (K.eventually_and ht hn))
  exact fun x hx => hno ⟨x,hx.1.1,x.law.eventually_mono
    (x.law.eventually_and hx.1.2 hx.2.2) fun _ hj => ⟨hj.1,hj.2.trans hx.2.1.symm⟩⟩

end CutColorEdge

section CutColorTest

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}

def cutMismatch (P : Point δ → Set (Ideal (Point δ))) (T : Set (Point δ)) (x : CutFiber P) : Prop :=
  ¬ (x.site ∈ T ↔ x.law.Eventually (· ∈ T))

theorem CutColorEdge.compatible (h : CutColorEdge P)
    (hp : ∀ x : CutFiber P, x.law.IsProper)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (s : Finset (Set (Point δ))) :
    ((cutFiberIdeal P hd hu).extendBy (finitePredicateUnion (cutMismatch P) s)).IsProper := by
  classical
  rw [Ideal.extendBy_isProper_iff_not_eventually]
  rintro ⟨D,hD,hs⟩
  let c (i : Point δ) : Set ↥s := {t | i ∈ t.val}
  obtain ⟨x,hx,he⟩ := h _ c D hD
  apply hs x ⟨hx,x.law.eventually_mono he fun _ hj => hj.1⟩
  rintro ⟨T,hT,hne⟩
  have eq (j : Point δ) (hj : c j = c x.site) : j ∈ T ↔ x.site ∈ T := by
    change (⟨T,hT⟩ : ↥s) ∈ c j ↔ _
    rw [hj]
    rfl
  apply hne
  refine ⟨fun hn => x.law.eventually_mono he fun _ hj => (eq _ hj.2).mpr hn,?_⟩
  intro ht
  by_contra hn
  exact (hp x).not_eventually_of_forall_not (fun _ hj => hn ((eq _ hj.1.2).mp hj.2))
    (x.law.eventually_and he ht)

end CutColorTest

section CutColorReturn

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}

theorem cutSelfReturn_iff (h : ∀ x : CutFiber P, x.law.IsUltrafilterDual)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) : CutSelfReturn P hd hu ↔ CutColorEdge P := by
  refine ⟨CutSelfReturn.edge,fun he => ?_⟩
  obtain ⟨K,hK,hle,hs⟩ := exists_ultrafilterDual_ideal_extending_family
    _ _ (he.compatible (fun x => (h x).1) hd hu)
  refine ⟨K,hK,hle,Ideal.ext fun S => ⟨?_,?_⟩⟩
  · intro ht
    apply K.subset_small (K.union_small ht (hs {j | S j}))
    intro x hx
    by_cases hn : S x.site
    · exact .inl hn
    exact .inr fun hiff => hn (hiff.mpr (((h x).small_or_compl_small S).resolve_left hx))
  intro ht
  apply K.subset_small (K.union_small ht (hs {j | S j}))
  intro x hx
  by_cases hn : x.law.Small S
  · exact .inr fun hiff => (h x).not_small_and_compl_small S ⟨hn,hiff.mp hx⟩
  exact .inl hn

end CutColorReturn

section LateCutFront

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}

def allLateCuts (k : Point δ → Cardinal.{u}) (i : Point δ) : Set (Ideal (Point δ)) :=
  {U | ∃ a, U ∈ HighContact k univ a i}

theorem allLateCuts.ultra (x : CutFiber (allLateCuts k)) : x.law.IsUltrafilterDual := by
  obtain ⟨a,u,_⟩ := x.valid
  exact u.ultra

def lateFront (k : Point δ → Cardinal.{u}) := clubSites (allLateCuts k)

theorem lateFront.mem_iff : i ∈ lateFront k E ↔ ∃ U a, U ∈ HighContact k E a i := by
  refine ⟨?_,?_⟩
  · rintro ⟨U,⟨a,w,ht⟩,he⟩
    exact ⟨U,a,⟨w.ultra,U.eventually_mono (U.eventually_and w.sites he)
      (fun _ hj => ⟨hj.2,hj.1.2⟩),w.finalSeg⟩,ht⟩
  rintro ⟨U,a,w,ht⟩
  exact ⟨U,⟨a,w.enlarge (subset_univ _),ht⟩,U.eventually_mono w.sites fun _ hj => hj.1⟩

theorem lateFront.mono (hs : S ⊆ T) : lateFront k S ⊆ lateFront k T := by
  rintro i ⟨U,hU,ht⟩
  exact ⟨U,hU,U.eventually_mono ht fun _ hj => hs hj⟩

theorem ClubReservoir.late (w : ClubReservoir E (HighContact k E a)) :
    PcfProject.Stationary (lateFront k E) := by
  refine stationary_mono ?_ (w.many _ IsClub.univ)
  rintro i ⟨U,hU,_⟩
  exact lateFront.mem_iff.mpr ⟨U,a,hU⟩

end LateCutFront

end InfinitaryCombinatorics.PCF
