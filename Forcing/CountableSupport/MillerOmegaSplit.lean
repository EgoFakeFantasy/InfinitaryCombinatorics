import MillerRowFusion
import MillerSuccessor

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Miller
open YesMetaZFC.SetTheory.Descriptive
variable {ω A T S : M.Domain}

variable {G : M.Domain → Prop}
local_alias "later" => extension_l M zf A T A G

/-- Common last step for tree orders. The input about the trees is
exactly the decision of arbitrary ground tables of positive bits. -/
theorem omega_split_of_rows (top : M.mem S A)
    (edge : ∀ p q, Entry_d M p q T ↔ M.mem p A ∧ M.mem q A ∧ M.MemberSubset p q)
    {B} (split : OmegaSplit_d M ω B)
    (resolve : ∀ p, M.mem p A → ∀ H,
      ∃ q, M.mem q A ∧ M.MemberSubset q p ∧ DecideRows_d M ω A H B q)
    (gen : Generic_d M A T A G) (ez : (later).Models ZFC)
    (e : M.Domain → (later).Domain)
    (checks : ∀ a s, Check_d M S a s → Qval_d M A T A G s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    : OmegaSplit_d (later) (e ω) (e B) := by
  have O : Cond_order_d M A T A := by
    refine ⟨fun p hp => (edge p p).mpr ⟨hp,hp,fun _ h => h⟩,?_,fun p _ pa =>
      (KP.mem_irrefl_d kp A ((edge p A).mp pa).2.1).elim⟩
    intro p q r hp _ hr pq qr
    exact (edge p r).mpr ⟨hp,hr,go ((edge p q).mp pq).2.2 ((edge q r).mp qr).2.2⟩
  constructor
  · intro X hx
    obtain ⟨x, h, rfl⟩ := (full B X).mp hx
    exact (subset_iff e inj full).mpr (split.1 x h)
  intro Y big
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs ω ω
  obtain_dep ⟨H, table⟩ := read_table Z O gen top e checks W Y
  let η := ((((Definable.nilEnv H).push ω).push A).push H).push B
  let φ : UnarySchema 4 := {
    code := closedₛ decideRows_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read q : φ.denote η q ↔ DecideRows_d M ω A H B q :=
    readₛ decideRows_sat_l M Z.1 (η.push q) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨q, gq, good⟩ := Mathias.meet Z gen φ η (by
    intro p hp
    obtain_dep ⟨q, hq, qp, h⟩ := resolve p hp H
    exact ⟨q, hq, (edge q p).mpr ⟨hq, hp, qp⟩, (read q).mpr h⟩)
  have mem {a b} : e a ∈ e b ↔ M.mem a b := image_member_l e inj full
  rcases (read q).mp good with ⟨j, hj, i, hi, no⟩ | ⟨X, xb, dense⟩
  · obtain_dep ⟨m, hm, im, b, bp, by'⟩ := big _ (mem.mpr hj) _ (mem.mpr hi)
    obtain ⟨n, hn, rfl⟩ := (full ω m).mp hm
    obtain_dep ⟨a, pair⟩ := (pairs).total j n
    have eq := kpair_unique_l (later) ez.1 (image_kpair_l e full pair) bp
    have aw := (prod a).mpr ⟨j, hj, n, hn, pair⟩
    obtain_dep ⟨p, gp, ap⟩ := (table a aw).mp (eq.symm ▸ by')
    obtain_dep ⟨r, gr, rq, rp⟩ := gen.directed q p gq gp
    exact (no ⟨r, (gen.proper r gr).1, ((edge r q).mp rq).2.2, n, hn, mem.mp im,
      p, (gen.proper p gp).1, ((edge r p).mp rp).2.2, a, pair, ap⟩).elim
  refine ⟨e X, mem.mpr xb, fun l hl n hn => ?_⟩
  obtain ⟨j, hj, rfl⟩ := (full ω l).mp hl
  obtain ⟨i, hi, rfl⟩ := (full ω n).mp hn
  let ρ := (((((Definable.nilEnv H).push ω).push A).push H).push X).push j
  let ψ : UnarySchema 6 := {
    code := closedₛ twoMarks_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have both Q : ψ.denote (ρ.push i) Q ↔ TwoMarks_d M ω A H X j i Q :=
    readₛ twoMarks_sat_l M Z.1 ((ρ.push i).push Q)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨D, hd⟩ := ZF.separation_exists_d zf ψ (ρ.push i) A
  obtain_dep ⟨Q, gQ, qd⟩ := gen.meets q gq D (by
    intro r hr
    obtain_dep ⟨P, hp, pr, h⟩ := dense j hj i hi r hr.1 ((edge r q).mp hr.2.2).2.2
    exact ⟨P, ⟨hp, fun e => KP.mem_irrefl_d kp A (e ▸ hp),
      (edge P r).mpr ⟨hp, hr.1, pr⟩⟩, (hd P).mpr ⟨hp, (both P).mpr h⟩⟩)
  have hit m (hm : M.mem m ω) (mark : RowMark_d M A H j m Q) :
      Entry_d (later) (e j) (e m) Y := by
    obtain_dep ⟨P, hp, qp, a, pair, ap⟩ := mark
    have gp := gen.upward Q P gQ hp ((edge Q P).mpr ⟨(gen.proper Q gQ).1, hp, qp⟩)
    exact ⟨e a, image_kpair_l e full pair,
      (table a ((prod a).mpr ⟨j, hj, m, hm, pair⟩)).mpr ⟨P, gp, ap⟩⟩
  obtain_dep ⟨⟨a, ha, ia, ax, ma⟩, b, hb, ib, bx, mb⟩ := (both Q).mp ((hd Q).mp qd).2
  exact ⟨⟨e a, mem.mpr ha, mem.mpr ia, mem.mpr ax, hit a ha ma⟩,
    e b, mem.mpr hb, mem.mpr ib, fun h => bx (mem.mp h), hit b hb mb⟩

/-- The splitters come from the designated family, even for an entire
sequence first appearing in the quotient. -/
theorem preserve_omega_split (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T S)
    (gen : Generic_d M A T A G) (ez : (later).Models ZFC)
    (e : M.Domain → (later).Domain)
    (checks : ∀ a s, Check_d M S a s → Qval_d M A T A G s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    {B} (split : OmegaSplit_d M ω B) : OmegaSplit_d (later) (e ω) (e B) := by
  exact omega_split_of_rows Z (order_top Z hw pos).2.1 pos.2.2.2 split
    (fun _ hp => resolve_rows Z hw pos split hp) gen ez e checks full inj

variable {X b α β B R D V δ F K : M.Domain} {U : M.Domain → Prop}
local_alias "cut" => fun p => M.mem p B ∧ U p

/-- Every new sequence is split by one member of the original family. -/
theorem omega_split_successor {ρ : Env M 0} (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K)
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U)
    (before : CheckedAt Z (fun N _ => OmegaSplit_d N) ω X b B R cut) :
    CheckedAt Z (fun N _ => OmegaSplit_d N) ω X b D V U := by
  exact checked_successor Z (fun N _ => OmegaSplit_d N)
    (omegaSplit_m (.bound 1) .newest)
    (fun N C η => omegaSplit_sat_l N C.1 η (.bound 1) .newest)
    (fun _ C _ _ _ _ X _ wn pos gen => preserve_omega_split C wn pos gen (B := X))
    hw it succ hb hr hd hv gen before

end Miller

end InfinitaryCombinatorics.CountableSupport
