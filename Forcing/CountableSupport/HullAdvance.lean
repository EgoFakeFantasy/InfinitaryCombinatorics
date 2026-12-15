import HullDecode

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω A α B R b β C S D V H K J p F W n L X χ I P N : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

/-- One pair of selectors and one ground lower bound suffice for
every cut, earlier generic, active condition and requested length.
The lower bound need not belong to the hull. -/
theorem hull_advance (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (row : Row_stage_d M α B R b) (next : Row_stage_d M β C S b)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (O : Cond_order_d M D V D) (gen : Generic_d M B R B U)
    (bits : Bits M ω D V H K)
    (kept : Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b B R U)
    (table : Continuations Z ω A C S b D V H J)
    (stable : ∀ G, Generic_d M C S C G →
      Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b C S G →
      ∀ q, Active M C D V G q → Entry_d M q p V →
        ∃ X, M.mem X A ∧ Possible M ω C D V H q X G)
    (hull : Hsub_d pairs ω χ I N) (closed : PairClosed M P)
    {f g} (sel : Chooser Z fitSchema P b f) (fn : M.mem f N)
    (ans : Chooser Z answerSchema P b g) (gn : M.mem g N)
    (bn : Inside M P N B) (rn : Inside M P N R)
    (wn : Inside M P N ω) (an : Inside M P N A) (cn : Inside M P N C)
    (sn : Inside M P N S) (dn : Inside M P N D) (vn : Inside M P N V)
    (hn : Inside M P N H) (jn : Inside M P N J) (pn : Inside M P N p)
    (finite : Inside M P N F) (requests : ∀ L n, M.mem n ω → M.MemberSubset L n →
      M.mem L F ∧ Inside M P N L)
    (trans : M.TransitiveSet P) (trace : Traced M N b A)
    {Y} (prod : M.IsCartesianProduct pairs Y D D) (codes : Traced M N b Y)
    {m} (master : Mstr_d M B R B N m) (gm : U m)
    (real : M.MemberSubset X ω) (lower : ∀ W, M.mem W N → M.mem W A → TailSub_d M ω X W)
    (can : Possible M ω B D V H p X U) {k} (hk : M.mem k ω) :
    HullMove Z ω A b B C S D V H N p X k U := by
  obtain_dep ⟨ez, j, cj, base⟩ := kept
  have gb := gen.upward m b gm row.base (row.top m master.1)
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l row.order zf gen gb
  have eq : j = e := by
    funext x
    obtain_dep ⟨a, ca, _⟩ := zf_check_l M zf row.base x
    exact qval_unique_l (cj x a ca) (chk x a ca)
  subst j
  obtain_dep ⟨τ, name⟩ := gname_exists_l zf row.base
  obtain_dep ⟨G, gv⟩ := name_value_l (R := R) (z := B) (U := U) name.1
  have filter := gname_value_l zf row.order gen name gv e chk
  obtain_dep ⟨a, ha, ctx⟩ := inside_context Z hull closed an bn cn sn dn vn hn jn pn
  obtain_dep ⟨t, ht, key⟩ := inside_triple Z hull closed ha wn finite
  have context := image_context e full ctx
  obtain_dep ⟨w, lift, fit⟩ := hull_witness Z hull closed sel fn row gen bn rn ht e chk filter _
    (fit_law ez.1 context (image_triple e full key) G)
    (fit_at Z enum onto hw row next first last O gen e chk full inj filter ez base table stable F)
  obtain ⟨W, wa, rfl⟩ := (full A w).mp fit.1
  have wN := traced_mem Z hull row bn.2 rn.2 trace gen master gm e chk full inj wa lift
  obtain_dep ⟨i, hi, tail⟩ := lower W wN wa
  obtain_dep ⟨l, hl, il, kl⟩ := above_two Z hw hi hk
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  obtain_dep ⟨z, hz, lz, answer⟩ := fit.2 _ (mem.mpr hl)
  obtain ⟨n, nw, rfl⟩ := (full ω z).mp hz
  have tr := ((hw.isOrdinal kp).mem nw).transitive l (mem.mp lz)
  obtain_dep ⟨L, cap⟩ := KP.intersection_exists_d kp n X
  obtain ⟨lf, inside⟩ := requests L n nw (fun x h => ((cap x).mp h).1)
  obtain_dep ⟨r, active, rp, hit⟩ := can n nw
  have acc := (accepted_iff Z ez.1 e full inj filter D V r).mpr active
  have sub : (later).MemberSubset (e L) (e n) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := (full L v).mp hv
    exact mem.mpr ((cap x).mp hx).1
  have request : Request_d (later) (e B) (e D) (e V) (e H) (e p) G (e L) := by
    refine ⟨e r, acc.1, acc.2, (edge r p V).mp rp, fun v hv => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (full L v).mp hv
    exact (edge x r H).mp (hit x ((cap x).mp hx).1 ((cap x).mp hx).2)
  obtain_dep ⟨u, hu, args⟩ := inside_triple Z hull closed
    (show Inside M P N W from ⟨trans A an.1 W wa, wN⟩)
    (show Inside M P N n from ⟨trans ω wn.1 n nw, hull_nat Z hull wn.2 n nw⟩) inside
  obtain_dep ⟨v, av⟩ := (pairs).total a u
  obtain_dep ⟨y, hy, ok⟩ := hull_witness Z hull closed ans gn row gen bn rn
    (Inside.pair Z hull closed ha hu av) e chk filter _
    (answer_law ez.1 context (image_kpair_l e full av) (image_triple e full args) G)
    (answer _ (mem.mpr lf) sub request)
  refine decode_move Z hull row bn.2 rn.2 prod codes last.mem gen master gm e chk full inj
    filter bits table nw (tr k kl) cap ?_ hy ok
  intro x hx late
  apply tail x hx
  rcases (hw.isOrdinal kp).wellOrder.linear.compare x (real x hx) i hi with eq | xi | ix
  · exact (late ((Z.1.eq_of_same_members x i eq).symm ▸ tr i il)).elim
  · exact (late (((hw.isOrdinal kp).mem nw).transitive i (tr i il) x xi)).elim
  exact ix
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
