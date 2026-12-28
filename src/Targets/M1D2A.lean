import HopfInvariantOne.Specs.MilnorSeqFacts
import HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.SeqFacts

/-- Card `M1D2A` (Milnor 1958, Lemma 8 at `p = 2`): combinatorial facts
for the correspondence `R ↦ I(R)` and the right-lex order. -/
theorem verify_m1d2a_seq_facts :
    HopfInvariantOne.Specs.MilnorSeqFacts.MilnorAdmissibleSeqFacts :=
  HopfInvariantOne.Impl.SteenrodMilnor.MilnorNondeg.SeqFacts.milnor_admissible_seq_facts
