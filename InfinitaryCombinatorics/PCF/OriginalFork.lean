import InfinitaryCombinatorics.PCF.ReverseEscape

/-!
# Three literal rows at the same moving heights under one and the same law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
  {A : Type u} {J' : Ideal A} {p : A → Point δ × ℕ}
  {r m g : ℕ → ℕ} {z : Point δ → Point δ} {B : Point δ → ℕ}
  {τ₀ : Cardinal.{u}} {r₀ : ℕ}
  {f : ℕ → Cardinal.{u}} {o : A → Point δ} {y : A → ℕ}
structure OriginalFork (k : Point δ → Cardinal.{u}) (E T : Set (Point δ)) (i : Point δ)
    (U : Ideal (Point δ)) (z t : Point δ → Point δ) (g : Point δ → ℕ)
    (τ : Cardinal.{u}) : Prop where
  cut : CutLaw T i U
  diverge : HeightDiverges U g
  source : ∀ j < i, U.Eventually fun l => j < z l
  ordered : U.Eventually fun j =>
    z j ∈ E ∧ z j < j ∧ j < t j ∧ t j < i ∧ omegaStep (k j) ≤ k (t j)
  left : HasTrueCofinality (frame (movingRow k z g) U) (length (horizontalRow k 0 i))
  centre : HasTrueCofinality (frame (pairedRow k g) U) (length τ)
  right : HasTrueCofinality (frame (movingRow k t g) U) (length (horizontalRow k 0 i))
  gap : omegaStep (omegaStep (k i)) < τ

theorem ReversalPacket.fork (v : ReversalPacket k G E T W s i U m r f B z)
    (h : CutRowData k μ G C) : ∃ t g τ, OriginalFork k E T i U z t g τ := by
  let y (j : Point δ) := B j - 1
  have hd : HeightDiverges U y := by
    intro n
    apply U.eventually_mono (v.budget (n+1))
    intro j hj
    dsimp [y]
    omega
  have hb : U.Eventually (fun j => y j < B j) :=
    U.eventually_mono (v.budget 0) fun j hj => Nat.sub_lt hj Nat.one_pos
  have hs : U.Le (U.pushforward id) := fun _ hx => hx
  have ha := (mk_ord_toType δ).le
  have hw := v.mixed h ha v.cut.ultra.1 hs (y := y) hb
  obtain ⟨hm,hl,hr,hc⟩ := v.escape h ha v.cut.ultra.1 hs (y := y) hb hd
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed
    (fun j => rowArray_regular h.aleph (j,m (y j)+1)) v.cut.ultra
  exact ⟨fun j => s (m (y j)) j,m ∘ y,τ,v.cut,hm,v.earlier,
    U.eventually_mono (U.eventually_and v.selected hw.order) (fun _ hx => ⟨hx.1.1,hx.2⟩),
    hl,ht,hr,hc _ ht⟩

end InfinitaryCombinatorics.PCF
