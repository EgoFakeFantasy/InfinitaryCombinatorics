import Formalizations.MeetingMAD.Safe
import Formalizations.MeetingMAD.Width
import Formalizations.MeetingMAD.Ramsey
import Formalizations.MeetingMAD.LinkCap

namespace Formalizations.MeetingMAD

open Set

theorem clique_small_union (r : ℕ) (V : VertexBank)
    (A B : Bank (Finset ℕ))
    (hA : Small (fun n => cliqueRank r (V n)) A)
    (hB : Small (fun n => cliqueRank r (V n)) B) :
    Small (fun n => cliqueRank r (V n)) (fun n => A n ∪ B n) := by
  classical
  obtain ⟨K,N,hN⟩ := hA
  obtain ⟨L,M,hM⟩ := hB
  obtain ⟨R,hR⟩ := finite_ramsey (γ := Bool) r (max K L + 1)
  refine ⟨R,max N M,fun n hn => ?_⟩
  apply cliqueRank_le_iff.mpr
  intro X hXV hX
  by_contra! hcard
  obtain ⟨Y,hYX,hY,a,ha⟩ := hR X (by omega)
    (fun e => if e ∈ A n then true else false)
  cases a
  · have hcl : Clique r (B n) Y := by
      intro e he hc
      have hcol := ha e he hc
      have hnot : e ∉ A n := by
        intro h
        simp [h] at hcol
      exact (hX e (he.trans hYX) hc).resolve_left hnot
    have hle := card_le_cliqueRank (hYX.trans hXV) hcl
    have hcap := hM n (by omega)
    change cliqueRank r (V n) (B n) ≤ L at hcap
    omega
  · have hcl : Clique r (A n) Y := by
      intro e he hc
      have hcol := ha e he hc
      by_contra hnot
      simp [hnot] at hcol
    have hle := card_le_cliqueRank (hYX.trans hXV) hcl
    have hcap := hN n (by omega)
    change cliqueRank r (V n) (A n) ≤ K at hcap
    omega

def singletonEdges (V : Finset ℕ) : Finset (Finset ℕ) :=
  V.image (fun x => ({x} : Finset ℕ))

theorem singletonEdges_card (V : Finset ℕ) :
    (singletonEdges V).card = V.card := by
  unfold singletonEdges
  exact Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_inj.mp h)

theorem edgeDomain_one (V : Finset ℕ) :
    edgeDomain 1 V = (↑(singletonEdges V) : Set (Finset ℕ)) := by
  ext e
  constructor
  · intro he
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp he.2
    exact Finset.mem_image.mpr ⟨x,he.1 (Finset.mem_singleton_self _),rfl⟩
  · intro he
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    exact ⟨Finset.singleton_subset_iff.mpr hx,Finset.card_singleton _⟩

theorem cliqueRank_one (V : Finset ℕ) (H : Set (Finset ℕ)) :
    cliqueRank 1 V H = width (singletonEdges V) H := by
  classical
  let U := V.filter (fun x => ({x} : Finset ℕ) ∈ H)
  have hU : U ⊆ V := Finset.filter_subset _ _
  have hcl : Clique 1 H U := by
    intro e he hc
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hc
    exact (Finset.mem_filter.mp (he (Finset.mem_singleton_self _))).2
  have heq : cliqueRank 1 V H = U.card := by
    apply le_antisymm
    · apply cliqueRank_le_iff.mpr
      intro T hTV hT
      apply Finset.card_le_card
      intro x hx
      exact Finset.mem_filter.mpr ⟨hTV hx,hT _ (Finset.singleton_subset_iff.mpr hx)
        (Finset.card_singleton _)⟩
    · exact card_le_cliqueRank hU hcl
  rw [heq]
  unfold width
  have he : (singletonEdges V).filter (· ∈ H) = singletonEdges U := by
    ext e
    constructor
    · intro he
      obtain ⟨hem,hH⟩ := Finset.mem_filter.mp he
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hem
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hH⟩,rfl⟩
    · intro he
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,(Finset.mem_filter.mp hx).1,rfl⟩,
        (Finset.mem_filter.mp hx).2⟩
  exact (congrArg Finset.card he).trans (singletonEdges_card U) |>.symm

theorem clique_one_no_survival (V : VertexBank) (hg : Growing V) (c : ℕ → ℕ) :
    ¬EmptySurvives (fun n => edgeDomain 1 (V n)) (fun n => cliqueRank 1 (V n)) c := by
  intro hs
  have hr : (fun n => cliqueRank 1 (V n)) = fun n => width (singletonEdges (V n)) := by
    funext n H
    exact cliqueRank_one (V n) H
  have hD : (fun n => edgeDomain 1 (V n)) = fun n => (↑(singletonEdges (V n)) : Set (Finset ℕ)) := by
    funext n
    exact edgeDomain_one (V n)
  rw [hr,hD] at hs
  apply width_no_survival (fun n => singletonEdges (V n)) c _ hs
  intro K N
  obtain ⟨n,hn,hbig⟩ := hg K N
  exact ⟨n,hn,by rw [singletonEdges_card]; exact hbig⟩

theorem derivative_cap_congr {α : Type*} {D : Set α} {r : Set α → ℕ}
    {c d : ℕ → ℕ} (j : ℕ) (h : ∀ i < j, c i = d i) (A : Set α) :
    derivative D r c j A = derivative D r d j A := by
  induction j generalizing A with
  | zero => rfl
  | succ j ih =>
    rw [derivative,derivative,h j (Nat.lt_succ_self _)]
    simp only [ih (fun i hi => h i (by omega))]

theorem cliqueRank_le_of_edge_imp {r : ℕ} {V : Finset ℕ} {A B : Set (Finset ℕ)}
    (h : ∀ e ∈ edgeDomain r V, e ∈ A → e ∈ B) :
    cliqueRank r V A ≤ cliqueRank r V B := by
  apply cliqueRank_le_iff.mpr
  intro U hUV hU
  apply card_le_cliqueRank hUV
  intro e he hc
  exact h e ⟨he.trans hUV,hc⟩ (hU e he hc)

def liftDerivative (r : ℕ) (V : Finset ℕ) (c : ℕ → ℕ)
    (j : ℕ) (H : Set (Finset ℕ)) : Set (Finset ℕ) :=
  { e | ∃ x ∈ V, ∃ t ∈ edgeDomain r (forwardPool V x), e = insert x t ∧
    t ∈ derivative (edgeDomain r (forwardPool V x)) (cliqueRank r (forwardPool V x)) c j (link x H) }

theorem liftDerivative_admissible {r : ℕ} {V : Finset ℕ} {c j H} :
    liftDerivative r V c j H ⊆ edgeDomain (r+1) V := by
  intro e he
  obtain ⟨x,hx,t,ht,rfl,_⟩ := he
  have hnot : x ∉ t := fun hh => not_mem_forwardPool _ _ (ht.1 hh)
  exact ⟨Finset.insert_subset hx (ht.1.trans (forwardPool_subset _ _)),
    by rw [Finset.card_insert_of_notMem hnot,ht.2]⟩

theorem liftDerivative_mono {r : ℕ} {V : Finset ℕ} {c j} :
    Monotone (liftDerivative r V c j) := by
  intro H G hHG e he
  obtain ⟨x,hx,t,ht,he,hder⟩ := he
  have hl : link x H ⊆ link x G := fun _ he => hHG he
  exact ⟨x,hx,t,ht,he,derivative_mono
    (D := edgeDomain r (forwardPool V x))
    (rank := cliqueRank r (forwardPool V x)) (cap := c)
    (fun _ _ h => cliqueRank_mono (Finset.Subset.refl _) h) j hl hder⟩

def LinkBound (r : ℕ) (V : VertexBank) (c : ℕ → ℕ) (j : ℕ)
    (H : Bank (Finset ℕ)) (L : ℕ) : Prop :=
  ∃ N, ∀ n ≥ N, ∀ x ∈ V n,
    cliqueRank r (forwardPool (V n) x)
      (derivative (edgeDomain r (forwardPool (V n) x))
        (cliqueRank r (forwardPool (V n) x)) c j (link x (H n))) ≤ L

theorem forwardPool_mono {V U : Finset ℕ} (h : V ⊆ U) (x : ℕ) :
    forwardPool V x ⊆ forwardPool U x := by
  intro y hy
  exact Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2⟩

theorem LinkBound.restrict {r : ℕ} {V U : VertexBank} {c j H L}
    (h : LinkBound r V c j H L) (hUV : Subbank U V) :
    LinkBound r U c j H L := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun n hn x hx => ?_⟩
  have hs := forwardPool_mono (hUV n) x
  exact le_trans (cliqueRank_mono hs (clique_derivative_restrict hs
    (Set.Subset.rfl) c j)) (hN n hn x (hUV n hx))

theorem LinkBound.cap_congr {r : ℕ} {V : VertexBank} {c d j H L}
    (h : LinkBound r V c j H L) (hcd : ∀ i < j, c i = d i) :
    LinkBound r V d j H L := by
  obtain ⟨N,hN⟩ := h
  exact ⟨N,fun n hn x hx => by rw [← derivative_cap_congr j hcd]; exact hN n hn x hx⟩

theorem bound_lift_to_link {r : ℕ} {V U : VertexBank} (hUV : Subbank U V)
    {c j H L}
    (h : TailBound (fun n => linkMax r (U n))
      (fun n => liftDerivative r (V n) c j (H n)) L) :
    LinkBound r U c j H L := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun n hn x hx => ?_⟩
  apply le_trans _ (le_trans (link_le_linkMax hx) (hN n hn))
  apply cliqueRank_le_of_edge_imp
  intro t ht hder
  have hs := forwardPool_mono (hUV n) x
  exact ⟨x,hUV n hx,t,edgeDomain_mono hs ht,rfl,
    clique_derivative_restrict hs (Set.Subset.rfl) c j hder⟩

universe v
variable {P : Type v} [Preorder P]

/-- One derivative stage. If its lifted family were positive, the actual
positive hitting extension would contradict the preceding link cap. -/
theorem next_link_cap {r : ℕ} (hr : 0 < r) (hc : ChainUpper P)
    {V₀ V : VertexBank} (hV : Subbank V V₀) (hg : Growing V)
    (φ : P → Bank (Finset ℕ)) (hm : ∀ a b, a ≤ b → TailSubset (φ a) (φ b))
    (hhit : DenseHit (fun n => edgeDomain (r+1) (V₀ n))
      (fun n => cliqueRank (r+1) (V₀ n)) φ)
    (p : P) (c : ℕ → ℕ) (j : ℕ)
    (hprev : ∀ q, p ≤ q → LinkBound r V c j (φ q) (c j)) :
    ∃ q, p ≤ q ∧ ∃ U, Subbank U V ∧ Growing U ∧
      ∃ L, ∀ u, q ≤ u → LinkBound r U c (j+1) (φ u) L := by
  classical
  let ψ : P → Bank (Finset ℕ) := fun q n => liftDerivative r (V n) c (j+1) (φ q n)
  have hψmono : ∀ a b, a ≤ b → TailSubset (ψ a) (ψ b) := by
    intro a b hab
    obtain ⟨N,hN⟩ := hm a b hab
    exact ⟨N,fun n hn => liftDerivative_mono (hN n hn)⟩
  have hψsmall : ∀ q, p ≤ q → Small (fun n => cliqueRank (r+1) (V n)) (ψ q) := by
    intro q hq
    by_contra hnot
    have hpos := (positive_iff_not_small _ _).2 hnot
    have hpos₀ : Positive (fun n => cliqueRank (r+1) (V₀ n)) (ψ q) := by
      intro k N
      obtain ⟨n,hn,hbig⟩ := hpos k N
      exact ⟨n,hn,lt_of_lt_of_le hbig (cliqueRank_mono (hV n) (Set.Subset.rfl))⟩
    have hAdm : Admissible (fun n => edgeDomain (r+1) (V₀ n)) (ψ q) :=
      fun n => liftDerivative_admissible.trans (edgeDomain_mono (hV n))
    obtain ⟨u,hqu,hbad⟩ := hhit q (ψ q) hAdm hpos₀
    obtain ⟨N,hN⟩ := hm q u hqu
    obtain ⟨M,hM⟩ := hprev u (hq.trans hqu)
    apply hbad
    refine ⟨max N M,fun n hn => Set.disjoint_left.mpr ?_⟩
    intro e he hEu
    obtain ⟨x,hx,t,ht,heq,hder⟩ := he
    have hins : insert t (link x (φ q n)) ⊆ link x (φ u n) := by
      apply Set.insert_subset
      · change insert x t ∈ φ u n
        rwa [← heq]
      · intro s hs
        exact hN n (by omega) hs
    have hmono := derivative_mono
      (D := edgeDomain r (forwardPool (V n) x))
      (rank := cliqueRank r (forwardPool (V n) x))
      (cap := c) (fun _ _ h => cliqueRank_mono (Finset.Subset.refl _) h) j hins
    have hle := cliqueRank_mono (r := r) (Finset.Subset.refl (forwardPool (V n) x)) hmono
    exact not_lt_of_ge (le_trans hle (hM n (by omega) x hx)) hder.2
  obtain ⟨q,hq,U,hU,hgU,L,hL⟩ :=
    cone_link_bound hr hc ψ hψmono p V hg hψsmall
  exact ⟨q,hq,U,hU,hgU,L,fun u hu => bound_lift_to_link hU (hL u hu)⟩

/-- The data recorded at a cap-refinement stage. All earlier derivative
bounds refer to the same actual lower domain; the cap sequence is finite
information extended by the next stage. -/
structure LinkState (r : ℕ) (V₀ : VertexBank) (φ : P → Bank (Finset ℕ))
    (j : ℕ) where
  p : P
  V : VertexBank
  sub : Subbank V V₀
  grows : Growing V
  c : ℕ → ℕ
  bound : ∀ i ≤ j, ∀ q, p ≤ q → LinkBound r V c i (φ q) (c i)

namespace LinkState

variable {r : ℕ} {V₀ : VertexBank} {φ : P → Bank (Finset ℕ)}

noncomputable def next {j : ℕ} (s : LinkState r V₀ φ j)
    (hr : 0 < r) (hc : ChainUpper P)
    (hm : ∀ a b, a ≤ b → TailSubset (φ a) (φ b))
    (hhit : DenseHit (fun n => edgeDomain (r+1) (V₀ n))
      (fun n => cliqueRank (r+1) (V₀ n)) φ) :
    {t : LinkState r V₀ φ (j+1) // s.p ≤ t.p ∧ Subbank t.V s.V ∧
      ∀ i ≤ j, t.c i = s.c i} := by
  classical
  apply Classical.choice
  obtain ⟨q,hq,U,hU,hg,L,hL⟩ := next_link_cap hr hc s.sub s.grows
    φ hm hhit s.p s.c j (s.bound j le_rfl)
  let d : ℕ → ℕ := fun i => if i = j+1 then L else s.c i
  have hdc : ∀ i ≤ j, d i = s.c i := fun i hi => if_neg (by omega)
  have hb : ∀ i ≤ j+1, ∀ u, q ≤ u → LinkBound r U d i (φ u) (d i) := by
    intro i hi u hu
    by_cases he : i = j+1
    · subst i
      have h : LinkBound r U d (j+1) (φ u) L :=
        (hL u hu).cap_congr (fun i hi => (hdc i (by omega)).symm)
      simpa only [d,if_pos rfl] using h
    · have hij : i ≤ j := by omega
      have h : LinkBound r U d i (φ u) (s.c i) :=
        ((s.bound i hij u (hq.trans hu)).restrict hU).cap_congr
          (fun k hk => (hdc k (by omega)).symm)
      rw [hdc i hij]
      exact h
  exact ⟨⟨⟨q,U,fun n => (hU n).trans (s.sub n),hg,d,hb⟩,hq,hU,hdc⟩⟩

end LinkState

/-- Diagonalize a decreasing sequence of growing vertex banks by using
one arbitrarily large late row from each successive bank. -/
theorem growing_diagonal (V : ℕ → VertexBank) (hg : ∀ j, Growing (V j))
    (hsub : ∀ i j, i ≤ j → Subbank (V j) (V i)) :
    ∃ T : VertexBank, Growing T ∧ ∀ j, ∃ N, ∀ n ≥ N, T n ⊆ V j n := by
  classical
  choose row hrow hbig using (fun j N => hg j (j+1) N)
  let idx : ℕ → ℕ := Nat.rec (row 0 0) (fun j n => row (j+1) (n+1))
  let arg : ℕ → ℕ := fun j => match j with
    | 0 => 0
    | i+1 => idx i + 1
  have hidx (j : ℕ) : idx j = row j (arg j) := by cases j <;> rfl
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ (fun m => by
    rw [hidx (m+1)]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hrow (m+1) (arg (m+1))))
  let T : VertexBank := fun n =>
    @dite (Finset ℕ) (∃ j : ℕ, idx j = n) (Classical.propDecidable _) (fun h => V (Classical.choose h) n) (fun _ => ∅)
  have hT (j : ℕ) : T (idx j) = V j (idx j) := by
    have h : ∃ i, idx i = idx j := ⟨j,rfl⟩
    have he : Classical.choose h = j := hstrict.injective (Classical.choose_spec h)
    simp [T,h,he]
  refine ⟨T,?_,?_⟩
  · intro k N
    let j := max k N
    refine ⟨idx j,le_trans (le_max_right _ _) (hstrict.id_le j),?_⟩
    rw [hT,hidx]
    exact lt_of_le_of_lt (by dsimp [j]; omega) (hbig j (arg j))
  · intro j
    refine ⟨idx j,fun n hn => ?_⟩
    rcases Classical.em (∃ i, idx i = n) with h | h
    · obtain ⟨i,rfl⟩ := h
      have hj : j ≤ i := by
        by_contra! hh
        exact not_lt_of_ge hn (hstrict hh)
      rw [hT]
      exact hsub j i hj _
    · simp only [T,dite_eq_right h]
      exact Finset.empty_subset _

/-- The least anchor of a nonempty finite pool leaves all other vertices
in its forward pool. -/
theorem forwardPool_min_card (T : Finset ℕ) (hT : T.Nonempty) :
    (forwardPool T (T.min' hT)).card + 1 = T.card := by
  have he : forwardPool T (T.min' hT) = T.erase (T.min' hT) := by
    ext x
    simp only [forwardPool,Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨hx,hlt⟩
      exact ⟨ne_of_gt hlt,hx⟩
    · rintro ⟨hne,hx⟩
      exact ⟨hx,lt_of_le_of_ne (Finset.min'_le _ _ hx) hne.symm⟩
  rw [he,Finset.card_erase_add_one (Finset.min'_mem _ _)]

/-- An actual leading-anchor decomposition of a growing bank. -/
theorem growing_forward (T : VertexBank) (hT : Growing T) :
    ∃ a : ℕ → ℕ, (∀ n, (T n).Nonempty → a n ∈ T n) ∧
      Growing (fun n => forwardPool (T n) (a n)) := by
  classical
  let a : ℕ → ℕ := fun n => if h : (T n).Nonempty then (T n).min' h else 0
  refine ⟨a,fun n h => by simp [a,h,Finset.min'_mem],?_⟩
  intro k N
  obtain ⟨n,hn,hbig⟩ := hT (k+1) N
  have hne : (T n).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨n,hn,?_⟩
  change k < (forwardPool (T n) (a n)).card
  rw [show a n = (T n).min' hne by simp [a,hne]]
  have := forwardPool_min_card (T n) hne
  omega

/-- Repeated actual link-cap refinement produces a surviving lower-arity
bank. The countable upper state is used after all refinements, so no
incompatible states are combined. -/
theorem lower_survival_of_denseHit {r : ℕ} (hr : 0 < r) (hc : ChainUpper P)
    (V₀ : VertexBank) (hg₀ : Growing V₀) (φ : P → Bank (Finset ℕ))
    (hm : ∀ a b, a ≤ b → TailSubset (φ a) (φ b))
    (hhit : DenseHit (fun n => edgeDomain (r+1) (V₀ n))
      (fun n => cliqueRank (r+1) (V₀ n)) φ)
    (p₀ : P) (hs : ∀ q, p₀ ≤ q → Small (fun n => cliqueRank (r+1) (V₀ n)) (φ q)) :
    ∃ U : VertexBank, Growing U ∧ ∃ c : ℕ → ℕ,
      EmptySurvives (fun n => edgeDomain r (U n)) (fun n => cliqueRank r (U n)) c := by
  classical
  obtain ⟨p,hp,V,hV,hg,L,hL⟩ := cone_link_bound hr hc φ hm p₀ V₀ hg₀ hs
  let init : LinkState r V₀ φ 0 := {
    p := p
    V := V
    sub := hV
    grows := hg
    c := fun _ => L
    bound := by
      intro i hi q hq
      have he : i = 0 := by omega
      subst i
      obtain ⟨N,hN⟩ := hL q hq
      exact ⟨N,fun n hn x hx => le_trans (link_le_linkMax hx) (hN n hn)⟩ }
  let stages : ∀ j, LinkState r V₀ φ j :=
    Nat.rec init (fun _ s => (s.next hr hc hm hhit).val)
  have hstep (j : ℕ) : (stages j).p ≤ (stages (j+1)).p ∧
      Subbank (stages (j+1)).V (stages j).V ∧
      ∀ i ≤ j, (stages (j+1)).c i = (stages j).c i :=
    ((stages j).next hr hc hm hhit).property
  have hpmono : Monotone (fun j => (stages j).p) :=
    monotone_nat_of_le_succ (fun j => (hstep j).1)
  have hVanti : Antitone (fun j => (stages j).V) :=
    antitone_nat_of_succ_le (fun j => (hstep j).2.1)
  let c : ℕ → ℕ := fun j => (stages j).c j
  have hcagree : ∀ j i, i ≤ j → (stages j).c i = c i := by
    intro j
    induction j with
    | zero =>
      intro i hi
      have he : i = 0 := by omega
      subst i
      rfl
    | succ j ih =>
      intro i hi
      by_cases he : i = j+1
      · subst i
        rfl
      · have hij : i ≤ j := by omega
        exact ((hstep j).2.2 i hij).trans (ih i hij)
  obtain ⟨q,hq⟩ := hc _ hpmono
  obtain ⟨T,hT,htail⟩ := growing_diagonal (fun j => (stages j).V)
    (fun j => (stages j).grows) (fun i j hij => hVanti hij)
  obtain ⟨a,ha,hgrow⟩ := growing_forward T hT
  let U : VertexBank := fun n => forwardPool (T n) (a n)
  refine ⟨U,hgrow,c,?_⟩
  intro j
  have hb : LinkBound r (stages j).V c j (φ q) (c j) := by
    have h := ((stages j).bound j le_rfl q (hq j)).cap_congr
      (fun i hi => hcagree j i (by omega))
    exact h
  obtain ⟨N,hN⟩ := hb
  obtain ⟨M,hM⟩ := htail j
  refine ⟨max N M,fun n hn => ?_⟩
  change cliqueRank r (U n)
    (derivative (edgeDomain r (U n)) (cliqueRank r (U n)) c j ∅) ≤ c j
  by_cases hne : (T n).Nonempty
  · have hpool : U n ⊆ forwardPool ((stages j).V n) (a n) :=
      forwardPool_mono (hM n (by omega)) (a n)
    have hder := clique_derivative_restrict (r := r) hpool
      (empty_subset (link (a n) (φ q n))) c j
    exact le_trans (cliqueRank_mono hpool hder)
      (hN n (by omega) (a n) (hM n (by omega) (ha n hne)))
  · have hempty : T n = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have he : U n = ∅ := by simp [U,forwardPool,hempty]
    rw [he]
    apply cliqueRank_le_iff.mpr
    intro X hX _
    have hcard := Finset.card_le_card hX
    exact le_trans hcard (by simp)

/-- Safe states ordered by eventual inclusion. This is an actual
preorder; no incompatible pair is assumed to have a common upper. -/
def SafeState (D : Bank (Finset ℕ)) (r : ℕ → Set (Finset ℕ) → ℕ) (c : ℕ → ℕ) :=
  {A : Bank (Finset ℕ) // Safe D r c A}

instance (D : Bank (Finset ℕ)) (r : ℕ → Set (Finset ℕ) → ℕ) (c : ℕ → ℕ) :
    Preorder (SafeState D r c) where
  le A B := TailSubset A.val B.val
  le_refl A := TailSubset.refl A.val
  le_trans A B C hAB hBC := TailSubset.trans hAB hBC

theorem SafeState.chainUpper (D : Bank (Finset ℕ)) (r : ℕ → Set (Finset ℕ) → ℕ)
    (c : ℕ → ℕ) : ChainUpper (SafeState D r c) := by
  intro A hA
  obtain ⟨U,hU,hup⟩ := safe_chain_upper (fun j => (A j).val)
    (fun j => (A j).property) (fun i j hij => hA hij)
  exact ⟨⟨U,hU⟩,hup⟩

theorem SafeState.denseHit {D : Bank (Finset ℕ)} {r : ℕ → Set (Finset ℕ) → ℕ}
    {c : ℕ → ℕ} (hr : ∀ n, Monotone (r n))
    (hunion : ∀ A B : Bank (Finset ℕ), Small r A → Small r B →
      Small r (fun n => A n ∪ B n)) :
    DenseHit D r (fun A : SafeState D r c => A.val) := by
  intro A R hR hpos
  obtain ⟨U,hU,hle,hhit⟩ := safe_dense_hit hr hunion A.property hR hpos
  exact ⟨⟨U,hU⟩,hle,hhit⟩

/-- CH-free pure finite derivative collapse for every positive finite arity.
The inductive step is a finite link lowering, not a use of directed escape
at the higher arity. -/
theorem clique_no_survival (r : ℕ) (hr : 0 < r) (V : VertexBank) (hg : Growing V)
    (c : ℕ → ℕ) :
    ¬EmptySurvives (fun n => edgeDomain r (V n)) (fun n => cliqueRank r (V n)) c := by
  classical
  induction r generalizing V c with
  | zero => omega
  | succ r ih =>
    by_cases hz : r = 0
    · subst r
      exact clique_one_no_survival V hg c
    · have hr' : 0 < r := by omega
      intro hs
      let D : Bank (Finset ℕ) := fun n => edgeDomain (r+1) (V n)
      let rank : ℕ → Set (Finset ℕ) → ℕ := fun n => cliqueRank (r+1) (V n)
      let p₀ : SafeState D rank c := ⟨fun _ => ∅,safe_empty hs⟩
      have hpos : ∀ q : SafeState D rank c, p₀ ≤ q → Small rank q.val :=
        fun q _ => ⟨c 0,q.property.2 0⟩
      have hmono : ∀ n, Monotone (rank n) :=
        fun n _ _ h => cliqueRank_mono (Finset.Subset.refl _) h
      obtain ⟨U,hU,d,hd⟩ := lower_survival_of_denseHit hr'
        (SafeState.chainUpper D rank c) V hg
        (fun q : SafeState D rank c => q.val) (fun _ _ h => h)
        (SafeState.denseHit hmono (clique_small_union (r+1) V)) p₀ hpos
      exact ih hr' U hU d hd

/-- The cardinal-free directed receiver on a full growing finite-clique
bank. Restriction to a positive raw is obtained by choosing a growing
sequence of literal clique witnesses within that raw. -/
theorem clique_directed_escape (r : ℕ) (hr : 0 < r) (V : VertexBank)
    (hg : Growing V) :
    DirectedEscape (fun n => edgeDomain r (V n)) (fun n => cliqueRank r (V n)) := by
  apply directedEscape_of_no_survival (D := fun n => edgeDomain r (V n)) (r := fun n => cliqueRank r (V n))
    (fun n _ _ h => cliqueRank_mono (Finset.Subset.refl _) h)
  · intro K N
    obtain ⟨n,hn,hbig⟩ := hg K N
    exact ⟨n,hn,by change K < cliqueRank r (V n) (edgeDomain r (V n)); rw [cliqueRank_full]; exact hbig⟩
  · exact fun c => clique_no_survival r hr V hg c

/-- A literal clique witness bank can be chosen inside every positive raw,
including raw graphs with no edges on some physical rows. -/
theorem growing_witness_bank {r : ℕ} (hr : 0 < r) {V : VertexBank}
    {R : Bank (Finset ℕ)} (hR : Positive (fun n => cliqueRank r (V n)) R) :
    ∃ U : VertexBank, Subbank U V ∧ Growing U ∧ ∀ n, edgeDomain r (U n) ⊆ R n := by
  classical
  have hex (n : ℕ) : ∃ X ⊆ V n, X.card = cliqueRank r (V n) (R n) ∧ Clique r (R n) X := by
    by_cases hz : cliqueRank r (V n) (R n) = 0
    · refine ⟨∅,Finset.empty_subset _,by simp [hz],?_⟩
      intro e he hc
      have hcard := Finset.card_le_card he
      rw [Finset.card_empty] at hcard
      omega
    · obtain ⟨X,hX,hcl,hcard⟩ := exists_cliqueRank_witness (Nat.pos_of_ne_zero hz)
      exact ⟨X,hX,hcard,hcl⟩
  choose U hU hc hcl using hex
  refine ⟨U,hU,?_,fun n e he => hcl n e he.1 he.2⟩
  intro K N
  obtain ⟨n,hn,hbig⟩ := hR K N
  exact ⟨n,hn,by rw [hc]; exact hbig⟩

/-- The hereditary directed escape theorem for clique ideals: the given
raw positive array can be arbitrary, not a complete clique array. -/
theorem clique_robust_directed_escape (r : ℕ) (hr : 0 < r) (V : VertexBank)
    (R : Bank (Finset ℕ)) (hR : Positive (fun n => cliqueRank r (V n)) R)
    (F : Set (Bank (Finset ℕ))) (hF : CountablyDirected F)
    (hs : ∀ A ∈ F, Small (fun n => cliqueRank r (V n)) A) :
    ∃ S, (∀ n, S n ⊆ R n) ∧ Admissible (fun n => edgeDomain r (V n)) S ∧
      Positive (fun n => cliqueRank r (V n)) S ∧ ∀ A ∈ F, TailDisjoint S A := by
  classical
  obtain ⟨U,hU,hg,hedges⟩ := growing_witness_bank hr hR
  let φ : Bank (Finset ℕ) → Bank (Finset ℕ) := fun A n => A n ∩ edgeDomain r (U n)
  have hm : ∀ A B, TailSubset A B → TailSubset (φ A) (φ B) := by
    intro A B hab
    obtain ⟨N,hN⟩ := hab
    exact ⟨N,fun n hn x hx => ⟨hN n hn hx.1,hx.2⟩⟩
  have hsmall : ∀ A ∈ φ '' F, Small (fun n => cliqueRank r (U n)) A := by
    rintro _ ⟨A,hA,rfl⟩
    obtain ⟨K,N,hN⟩ := hs A hA
    exact ⟨K,N,fun n hn => le_trans (cliqueRank_mono (hU n) inter_subset_left) (hN n hn)⟩
  have hAdm : ∀ A ∈ φ '' F, Admissible (fun n => edgeDomain r (U n)) A := by
    rintro _ ⟨A,hA,rfl⟩ n
    exact inter_subset_right
  obtain ⟨S,hS,hpos,hdis⟩ :=
    clique_directed_escape r hr U hg (φ '' F) (hF.image φ hm) hAdm hsmall
  refine ⟨S,fun n => (hS n).trans (hedges n),
    fun n => (hS n).trans (edgeDomain_mono (hU n)),?_,?_⟩
  · intro K N
    obtain ⟨n,hn,hbig⟩ := hpos K N
    exact ⟨n,hn,lt_of_lt_of_le hbig (cliqueRank_mono (hU n) (Set.Subset.rfl))⟩
  · intro A hA
    obtain ⟨N,hN⟩ := hdis (φ A) ⟨A,hA,rfl⟩
    exact ⟨N,fun n hn => Set.disjoint_left.mpr
      (fun x hx hAx => Set.disjoint_left.mp (hN n hn) hx ⟨hAx,hS n hx⟩)⟩

/-- A numerical formulation of the pure collapse, uniformly on all
sufficiently large initial finite domains. -/
theorem canonical_clique_derivative_collapse (r : ℕ) (hr : 0 < r) (c : ℕ → ℕ) :
    ∃ j N : ℕ, ∀ n ≥ N,
      c j < cliqueRank r (Finset.range n)
        (derivative (edgeDomain r (Finset.range n)) (cliqueRank r (Finset.range n)) c j ∅) := by
  have hg : Growing Finset.range := by
    intro K N
    exact ⟨max (K+1) N,by omega,by rw [Finset.card_range]; omega⟩
  have h := clique_no_survival r hr Finset.range hg c
  unfold EmptySurvives TailBound at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  obtain ⟨N,_,hN⟩ := hj 0
  refine ⟨j,N,fun n hn => ?_⟩
  have hsub : Finset.range N ⊆ Finset.range n := Finset.range_mono hn
  have hmon := cliqueRank_mono (r := r) hsub
    (clique_derivative_restrict (r := r) hsub (H := ∅) (G := ∅) (Set.Subset.rfl) c j)
  exact lt_of_lt_of_le hN hmon

end Formalizations.MeetingMAD