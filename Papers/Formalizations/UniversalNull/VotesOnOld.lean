import Formalizations.UniversalNull.ForestModuli

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}

open RandomInput Guardrail.Prediction
variable {N : Structure.{u}} (Z' : N.Models ZFC) (e : M.Domain → N.Domain)
    (inj : Function.Injective e)
    (all : ∀ q v, N.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
variable {Ω : M.Domain → Prop} {S' P' f' x' y' u' v' : N.Domain}
    (gen : Generic_d M D V D Ω) (gs : ∀ v, N.mem v S' ↔ ∃ p, Ω p ∧ e p = v)
    (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (sys : System_d pairs w P X T R b D V)
    (bits : RowQuotient.Bits M w T R H K)
    (hk : M.mem k w) (py' : N.IsPowerSetOf P' (e w))
local_alias "edge" => image_entry_iff_l e inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l e inj all

variable (ord : Cond_order_d M T R T) (hb : M.mem b T)

include Z Z' inj all gen gs hw py sys bits hk py' ord hb in
theoremₛ votes_on_old (split : Split_d M w T R H) :
    ∃ f, N.IsSetFunctionFromTo (pairing Z') f P' P' ∧
      Uniform_d N (e w) f ∧ Separates_d N (e w) f ∧
      ∀ x, M.mem x P → ∀ y, Entry_d N (e x) y f → ∀ i, M.mem i w →
        (N.mem (e i) y ↔ ∃ p, Ω p ∧ ∃ a, Label_d M p k x a ∧ ent i a H) := by
  obtain_dep ⟨f,ff,reads⟩ := make_reading Z' py' (e P) S' (e H) (e k)
  refine ⟨f,ff,reading_uniform Z Z' e inj all gen gs hw py sys bits hk py' ord hb ff reads,
    reading_separates Z Z' e inj all gen gs hw py sys bits hk py' ord hb ff reads split,?_⟩
  intro x hx y xy i hi
  obtain_dep ⟨n,sn,hn⟩ := hw.1.2 i hi
  obtain_dep ⟨p,gp,dec⟩ := generic_decisions Z hw ord hb sys bits hk hn gen
  obtain_dep ⟨fp,m,hm,lev⟩ := (sys.2.1 p).mp (gen.proper _ gp).1
  obtain_dep ⟨a,ha,pa⟩ := lookup Z sys.1 fp hk hx
  have stable := stable_answer bits ha (dec _ hx _ pa i sn.predecessor_mem)
  exact (read_level Z Z' e inj all gen gs hw py sys bits hk py' gp hm lev
    (reads _ _ xy) (ff.input_mem_of_pairMember xy) hx (fun _ _ => Iff.rfl) pa hi stable).trans
    ((read_vote Z Z' e inj all gen gs sys bits hk gp hx pa stable).symm.trans
      (old_vote Z Z' e inj all gs))

include Z gen sys hk in
theoremₛ vote_common (hx : M.mem x P) (gp : Ω p) (gq : Ω q)
    (pa : Label_d M p k x a) (qc : Label_d M q k x c) :
    ∃ d, M.mem d T ∧ ent d a R ∧ ent d c R := by
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
  obtain_dep ⟨d,hd,rd⟩ := lookup Z sys.1 ((sys.2.1 r).mp (gen.proper _ gr).1).1 hk hx
  exact ⟨d,hd,((sys.2.2 _ _).mp rp).2.2 k hk x hx d a rd pa,
    ((sys.2.2 _ _).mp rq).2.2 k hk x hx d c rd qc⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
