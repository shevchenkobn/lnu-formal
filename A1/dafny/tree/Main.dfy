/**
 * Types & type members starting with lowercase letter are considered private.
 */

method Main() {
  var t := new Tree.Empty();
  print "hello, Dafny\n";
  assert 10 < 22;
}

class Tree {
  var children: seq<Tree>;
  var size: int;
  var minDepth: int;
  var maxDepth: int;

  method Size() returns (size: int) modifies this ensures Tree.Size() {
    if (this.size < 0) {
      var i := 0;
      this.size := 0;
      while i < |this.children|
        decreases |this.children| - i
      {
        var childSize := this.children[i].Size();
        this.size := this.size + childSize;
        i := i + 1;
      }
    }

    return this.size;
  }

  constructor(children: seq<Tree>) {
    this.children := children;
    new;
    this.init();
  }
  constructor Empty() {
    this.children := [];
    new;
    this.init();
  }

  method init() modifies this {
    this.size := -1;
    this.minDepth := -1;
    this.maxDepth := -1;
  }
}
